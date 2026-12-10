import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib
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

noncomputable def modpow_safety_wit_1 : Prop :=
  forall (a : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < 998244853)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) ,
  ((( &( "r" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int64 |-> (a))
  ** ((( &( "e" ) )) # Int64 |-> (e))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modpow_safety_wit_2 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modpow_safety_wit_3 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((r * a_2) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def modpow_safety_wit_4 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((r * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (r * a_2)) ”

noncomputable def modpow_safety_wit_5 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def modpow_safety_wit_6 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * a_2) 998244853)))
|--
  “ (((a_2 * a_2) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def modpow_safety_wit_7 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * a_2) 998244853)))
|--
  “ ((a_2 * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a_2 * a_2)) ”

noncomputable def modpow_safety_wit_8 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * a_2) 998244853)))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def modpow_safety_wit_9 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (((a_2 * a_2) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def modpow_safety_wit_10 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((a_2 * a_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a_2 * a_2)) ”

noncomputable def modpow_safety_wit_11 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> (a_2))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def modpow_safety_wit_12 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> ((Z.rem (a_2 * a_2) 998244853)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * a_2) 998244853)))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def modpow_safety_wit_13 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> ((Z.rem (a_2 * a_2) 998244853)))
  ** ((( &( "r" ) )) # Int64 |-> ((Z.rem (r * a_2) 998244853)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modpow_safety_wit_14 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> ((Z.rem (a_2 * a_2) 998244853)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((0 : Int) <= e_2) ” &&
  “ (1 <= 63) ” &&
  “ ((0 : Int) <= 1) ”

noncomputable def modpow_safety_wit_15 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((( &( "e" ) )) # Int64 |-> (e_2))
  ** ((( &( "a" ) )) # Int64 |-> ((Z.rem (a_2 * a_2) 998244853)))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modpow_entail_wit_1 : Prop :=
  (
forall (a : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < 998244853)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) ,
  TT && emp 
|--
  “ ((0 : Int) <= e) ” &&
  “ (e <= e) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 998244853) ” &&
  “ ((0 : Int) <= a) ” &&
  “ (a < 998244853) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < 998244853) ” &&
  “ ((Z.rem (1 * (Z.pow (a) (e))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ”
  &&  emp
) ∨
(
forall (a : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < 998244853)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) ,
  TT && emp 
|--
  “ ((Z.rem (1 * (Z.pow (a) (e))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ”
  &&  emp
)

noncomputable def modpow_entail_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (e : Int) ,
forall (PreH1 : ((0 : Int) <= a)) (PreH2 : (a < 998244853)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) ,
  ((Z.rem (1 * (Z.pow (a) (e))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))

noncomputable def modpow_entail_wit_2_1 : Prop :=
  (
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853)) ” &&
  “ ((Z.rem (a_2 * a_2) 998244853) < 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (r * a_2) 998244853)) ” &&
  “ ((Z.rem (r * a_2) 998244853) < 998244853) ” &&
  “ ((Z.rem ((Z.rem (r * a_2) 998244853) * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ”
  &&  emp
) ∨
(
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ ((Z.rem ((Z.rem (r * a_2) 998244853) * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ” &&
  “ ((Z.rem (r * a_2) 998244853) < 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (r * a_2) 998244853)) ” &&
  “ ((Z.rem (a_2 * a_2) 998244853) < 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def modpow_entail_wit_2_1_split_goal_1 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem ((Z.rem (r * a_2) 998244853) * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))

noncomputable def modpow_entail_wit_2_1_split_goal_2 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (r * a_2) 998244853) < 998244853)

noncomputable def modpow_entail_wit_2_1_split_goal_3 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (r * a_2) 998244853))

noncomputable def modpow_entail_wit_2_1_split_goal_4 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.rem (a_2 * a_2) 998244853) < 998244853)

noncomputable def modpow_entail_wit_2_1_split_goal_5 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853))

noncomputable def modpow_entail_wit_2_1_split_goal_6 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def modpow_entail_wit_2_1_split_goal_7 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def modpow_entail_wit_2_2 : Prop :=
  (
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= e) ” &&
  “ (e <= 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853)) ” &&
  “ ((Z.rem (a_2 * a_2) 998244853) < 998244853) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 998244853) ” &&
  “ ((Z.rem (r * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ”
  &&  emp
) ∨
(
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  TT && emp 
|--
  “ ((Z.rem (r * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853)) ” &&
  “ ((Z.rem (a_2 * a_2) 998244853) < 998244853) ” &&
  “ ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853)) ” &&
  “ ((Z.shiftr e_2 1) <= e) ” &&
  “ ((0 : Int) <= (Z.shiftr e_2 1)) ”
  &&  emp
)

noncomputable def modpow_entail_wit_2_2_split_goal_1 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.rem (r * (Z.pow ((Z.rem (a_2 * a_2) 998244853)) ((Z.shiftr e_2 1)))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))

noncomputable def modpow_entail_wit_2_2_split_goal_2 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.rem (a_2 * a_2) 998244853) < 998244853)

noncomputable def modpow_entail_wit_2_2_split_goal_3 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.rem (a_2 * a_2) 998244853))

noncomputable def modpow_entail_wit_2_2_split_goal_4 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((Z.shiftr e_2 1) <= e)

noncomputable def modpow_entail_wit_2_2_split_goal_5 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 ≠ (0 : Int))) (PreH11 : ((Z.land e_2 1) = (0 : Int))) ,
  ((0 : Int) <= (Z.shiftr e_2 1))

noncomputable def modpow_return_wit_1 : Prop :=
  (
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (Z.pow (a) (e)) 998244853)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 998244853) ”
  &&  emp
) ∨
(
forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 = (0 : Int))) ,
  TT && emp 
|--
  “ (r = (Z.rem (Z.pow (a) (e)) 998244853)) ”
  &&  emp
)

noncomputable def modpow_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (e : Int) (e_2 : Int) (a_2 : Int) (r : Int) ,
forall (PreH1 : ((0 : Int) <= e_2)) (PreH2 : (e_2 <= e)) (PreH3 : ((0 : Int) <= e)) (PreH4 : (e <= 998244853)) (PreH5 : ((0 : Int) <= a_2)) (PreH6 : (a_2 < 998244853)) (PreH7 : ((0 : Int) <= r)) (PreH8 : (r < 998244853)) (PreH9 : ((Z.rem (r * (Z.pow (a_2) (e_2))) 998244853) = (Z.rem (Z.pow (a) (e)) 998244853))) (PreH10 : (e_2 = (0 : Int))) ,
  (r = (Z.rem (Z.pow (a) (e)) 998244853))

noncomputable def solver_safety_wit_1 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 2000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000)) ,
  ((( &( "N" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((n + m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + m)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) ,
  ((( &( "ifac" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval ((n + m) + 1))
  ** ((( &( "fac" ) )) # Ptr |-> (retval))
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (((n + m) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n + m) + 1)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) ,
  ((( &( "ifac" ) )) # Ptr |->_)
  ** (int64Array.undef_full retval ((n + m) + 1))
  ** ((( &( "fac" ) )) # Ptr |-> (retval))
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 2000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000)) ,
  ((( &( "fac" ) )) # Ptr |->_)
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (((n + m) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n + m) + 1)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 2000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000)) ,
  ((( &( "fac" ) )) # Ptr |->_)
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) ,
  (int64Array.undef_full retval_2 ((n + m) + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval ((n + m) + 1))
  ** ((( &( "fac" ) )) # Ptr |-> (retval))
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) ,
  (int64Array.undef_full retval_2 ((n + m) + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (retval_2))
  ** (int64Array.undef_full retval ((n + m) + 1))
  ** ((( &( "fac" ) )) # Ptr |-> (retval))
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((retval + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg retval 1 ((n + m) + 1))
  ** (int64Array.undef_full retval_2 ((n + m) + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (retval_2))
  ** ((( &( "fac" ) )) # Ptr |-> (retval))
  ** ((( &( "N" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) (i + 1) (fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int))))
  ** (int64Array.undef_seg fac (i + 1) (N + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) (i + 1) (fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int))))
  ** (int64Array.undef_seg fac (i + 1) (N + 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_12 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i)) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((-9223372036854775808) <= ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.undef_seg fac i (N + 1))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((998244853 - 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (998244853 - 2)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.undef_seg ifac (0 : Int) (i - 1))
  ** (((ifac + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853)))
  ** (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.undef_seg ifac (0 : Int) (i - 1))
  ** (((ifac + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853)))
  ** (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ ((((Znth (i - i) il (0 : Int)) * i) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_24 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ (((Znth (i - i) il (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - i) il (0 : Int)) * i)) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ (((Znth (i - i) il (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - i) il (0 : Int)) * i)) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ (((Znth (i - i) il (0 : Int)) * i) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_24_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ ((-9223372036854775808) <= ((Znth (i - i) il (0 : Int)) * i)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i = (0 : Int))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i = (0 : Int))) ,
  ((( &( "W" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= N)) (PreH9 : (((@Zlength Int) (fl)) = (N + 1))) (PreH10 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH11 : (P080Factorials fl (N + 1))) (PreH12 : (P080InverseFactorials il i (N + 1))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : (i = (0 : Int))) ,
  ((( &( "D" ) )) # Ptr |->_)
  ** (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** ((( &( "K" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((m + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= N)) (PreH9 : (((@Zlength Int) (fl)) = (N + 1))) (PreH10 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH11 : (P080Factorials fl (N + 1))) (PreH12 : (P080InverseFactorials il i (N + 1))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : (i = (0 : Int))) ,
  ((( &( "D" ) )) # Ptr |->_)
  ** (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** ((( &( "K" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((m + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i = (0 : Int))) ,
  ((( &( "K" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((m + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i = (0 : Int))) ,
  ((( &( "K" ) )) # Ptr |->_)
  ** ((( &( "W" ) )) # Int |-> ((m + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (N = (n + m))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= N)) (PreH10 : (((@Zlength Int) (fl)) = (N + 1))) (PreH11 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il i (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH16 : (i = (0 : Int))) ,
  ((( &( "y" ) )) # Int |->_)
  ** (int64Array.full retval_2 ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** ((( &( "D" ) )) # Ptr |-> (retval_2))
  ** (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** ((( &( "K" ) )) # Ptr |-> (retval))
  ** ((( &( "W" ) )) # Int |-> ((m + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((y + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y + 1)) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  ((( &( "y" ) )) # Int |->_)
  ** (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_41 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_41_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_41_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((-9223372036854775808) <= ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((y - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y - 1)) ”

noncomputable def solver_safety_wit_43 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x - 1)) ”

noncomputable def solver_safety_wit_44 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_47 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_47_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_47_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))) ”

noncomputable def solver_safety_wit_48 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y - 1)) ”

noncomputable def solver_safety_wit_49 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”
)

noncomputable def solver_safety_wit_49_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_49_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”

noncomputable def solver_safety_wit_50 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_50_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_50_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_51 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y - 1)) ”

noncomputable def solver_safety_wit_52 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_52_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_52_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_53 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x - 1)) ”

noncomputable def solver_safety_wit_54 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_55 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y < (0 : Int))) (PreH2 : (x <= y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ False ”

noncomputable def solver_safety_wit_56 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x <= y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_57 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x <= y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_58 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x <= y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_59 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ False ”

noncomputable def solver_safety_wit_60 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_61 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_61_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_61_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”

noncomputable def solver_safety_wit_62 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((x + y) - 1) - y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x + y) - 1) - y)) ”

noncomputable def solver_safety_wit_63 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_64 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_65 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_66 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_66_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_66_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”

noncomputable def solver_safety_wit_67 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_68 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_69 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_70 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_71 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_72 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_73 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_74 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_75 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_76 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x <= y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ False ”

noncomputable def solver_safety_wit_77 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x <= y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_78 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x <= y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_79 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x <= y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_80 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x > ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ False ”

noncomputable def solver_safety_wit_81 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_82 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_82_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_82_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”

noncomputable def solver_safety_wit_83 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((x + y) - 1) - x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x + y) - 1) - x)) ”

noncomputable def solver_safety_wit_84 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_85 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_86 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_87 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_87_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_87_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”

noncomputable def solver_safety_wit_88 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_89 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_90 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_91 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_92 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_93 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_94 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_95 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_95_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_95_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))) ”

noncomputable def solver_safety_wit_96 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y - 1)) ”

noncomputable def solver_safety_wit_97 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”
)

noncomputable def solver_safety_wit_97_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_97_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853))) ”

noncomputable def solver_safety_wit_98 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_98_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_98_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_99 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y - 1)) ”

noncomputable def solver_safety_wit_100 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”
)

noncomputable def solver_safety_wit_100_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_100_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int)))) ”

noncomputable def solver_safety_wit_101 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x - 1)) ”

noncomputable def solver_safety_wit_102 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x > y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_103 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y < (0 : Int))) (PreH2 : (x > y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ False ”

noncomputable def solver_safety_wit_104 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x > y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_105 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x > y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_106 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y >= (0 : Int))) (PreH2 : (x > y)) (PreH3 : ((0 : Int) <= ((x * W) + y))) (PreH4 : (((x * W) + y) < ((n + 1) * W))) (PreH5 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH6 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH8 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH9 : (N <= INT_MAX)) (PreH10 : (m <= INT_MAX)) (PreH11 : (N >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_107 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ False ”

noncomputable def solver_safety_wit_108 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_109 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_109_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_109_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int)))) ”

noncomputable def solver_safety_wit_110 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((x + y) - 1) - y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x + y) - 1) - y)) ”

noncomputable def solver_safety_wit_111 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_112 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_113 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_114 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_114_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_114_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int)))) ”

noncomputable def solver_safety_wit_115 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_116 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_117 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_118 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_119 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_120 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_121 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_122 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_123 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_124 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x > y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ False ”

noncomputable def solver_safety_wit_125 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x > y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_126 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x > y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_127 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : (y <= ((x + y) - 1))) (PreH3 : (y >= (0 : Int))) (PreH4 : (x > y)) (PreH5 : ((0 : Int) <= ((x * W) + y))) (PreH6 : (((x * W) + y) < ((n + 1) * W))) (PreH7 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH8 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH9 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH10 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH11 : (N <= INT_MAX)) (PreH12 : (m <= INT_MAX)) (PreH13 : (N >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (y <= m)) (PreH16 : (N = (n + m))) (PreH17 : (W = (m + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 2000)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (m <= 2000)) (PreH22 : (((@Zlength Int) (fl)) = (N + 1))) (PreH23 : (((@Zlength Int) (il)) = (N + 1))) (PreH24 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH25 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH26 : (P080Factorials fl (N + 1))) (PreH27 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH30 : (1 <= x)) (PreH31 : (x <= n)) (PreH32 : (1 <= y)) (PreH33 : (y <= (m + 1))) (PreH34 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_128 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x > ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ False ”

noncomputable def solver_safety_wit_129 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_130 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_130_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_130_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int)))) ”

noncomputable def solver_safety_wit_131 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((x + y) - 1) - x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x + y) - 1) - x)) ”

noncomputable def solver_safety_wit_132 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_133 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_134 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_135 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”
)

noncomputable def solver_safety_wit_135_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_135_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int)))) ”

noncomputable def solver_safety_wit_136 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((x + y) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x + y) - 1)) ”

noncomputable def solver_safety_wit_137 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((x + y) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + y)) ”

noncomputable def solver_safety_wit_138 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_139 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_140 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_141 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_142 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_143 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_144 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853)) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853)) ”
)

noncomputable def solver_safety_wit_144_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_144_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853)) ”

noncomputable def solver_safety_wit_145 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_146 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_147 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_148 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_149 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_150 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853)) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853)) ”
)

noncomputable def solver_safety_wit_150_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_150_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((-9223372036854775808) <= ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853)) ”

noncomputable def solver_safety_wit_151 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) ≠ (-9223372036854775808)) ∨ (998244853 ≠ (-1))) ” &&
  “ (998244853 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_152 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_153 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_154 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** ((( &( "val" ) )) # Int64 |-> ((((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (998244853 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 998244853) ”

noncomputable def solver_safety_wit_155 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y + 1)) ”

noncomputable def solver_safety_wit_156 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_157 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ ((y + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y + 1)) ”

noncomputable def solver_safety_wit_158 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** ((( &( "D" ) )) # Ptr |-> (D))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_159 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((x + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x + 1)) ”

noncomputable def solver_safety_wit_160 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) ,
  (((retval + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
  ** (int64Array.undef_seg retval 1 ((n + m) + 1))
  ** (int64Array.undef_full retval_2 ((n + m) + 1))
|--
  EX fl : (List Int),
  “ ((n + m) = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((n + m) + 1)) ” &&
  “ (((@Zlength Int) (fl)) = 1) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 1)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg retval (0 : Int) 1 fl)
  ** (int64Array.undef_seg retval 1 ((n + m) + 1))
  ** (int64Array.undef_full retval_2 ((n + m) + 1))
) ∨
(
forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (1 <= 9223372036854775807)) (PreH2 : (1 >= (-9223372036854775808))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : (retval ≠ (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 2000)) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 2000)) ,
  (((retval + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (1))
|--
  EX fl : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((n + m) + 1)) ” &&
  “ (((@Zlength Int) (fl)) = 1) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 1)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg retval (0 : Int) 1 fl)
)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) (i + 1) (fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int))))
  ** (int64Array.undef_seg fac (i + 1) (N + 1))
  ** (int64Array.undef_full ifac (N + 1))
|--
  EX fl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl_2)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (((((@Znth Int) (j) (fl_2) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg fac (0 : Int) (i + 1) fl_2)
  ** (int64Array.undef_seg fac (i + 1) (N + 1))
  ** (int64Array.undef_full ifac (N + 1))
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (((((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))))) ∧ (((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))) < 998244853))) ” &&
  “ (((@Zlength Int) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (((((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))))) ∧ (((@Znth Int) (j) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int)))) ((0 : Int))) < 998244853)))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (((@Zlength Int) ((fl ++ ((Z.rem ((Znth ((i - 1) - (0 : Int)) fl (0 : Int)) * i) 998244853) :: (@List.nil Int))))) = (i + 1))

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (Z.pow ((Znth (N - (0 : Int)) fl (0 : Int))) ((998244853 - 2))) 998244853))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244853)) (PreH4 : (i > N)) (PreH5 : (N = (n + m))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 2000)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 2000)) (PreH10 : (1 <= i)) (PreH11 : (i <= (N + 1))) (PreH12 : (((@Zlength Int) (fl)) = i)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.undef_seg ifac (0 : Int) N)
  ** (((ifac + (N * sizeof(INT64)))) # Int64 |-> (retval))
  ** (int64Array.seg fac (0 : Int) i fl)
|--
  EX fl_2 : (List Int), EX il : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= N) ” &&
  “ (N <= N) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - N)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il N (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - N))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.undef_seg ifac (0 : Int) N)
  ** (int64Array.seg ifac N (N + 1) il)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval >= (-9223372036854775808))) (PreH3 : (retval = (Z.rem (Z.pow ((Znth (N - (0 : Int)) fl (0 : Int))) ((998244853 - 2))) 998244853))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval < 998244853)) (PreH6 : (i > N)) (PreH7 : (N = (n + m))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (1 <= i)) (PreH13 : (i <= (N + 1))) (PreH14 : (((@Zlength Int) (fl)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (((ifac + (N * sizeof(INT64)))) # Int64 |-> (retval))
|--
  EX il : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= N) ” &&
  “ (N <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - N)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il N (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - N))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg ifac N (N + 1) il)
)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.undef_seg ifac (0 : Int) (i - 1))
  ** (((ifac + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853)))
  ** (int64Array.seg ifac i (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= N) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = ((N + 1) - (i - 1))) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (i - 1) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - (i - 1)))) -> (((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.undef_seg ifac (0 : Int) (i - 1))
  ** (int64Array.seg ifac (i - 1) (N + 1) il_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (ifac : Int) ,
forall (PreH1 : ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853) <= 9223372036854775807)) (PreH2 : ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853) >= (-9223372036854775808))) (PreH3 : (N = (n + m))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= N)) (PreH10 : (((@Zlength Int) (fl)) = (N + 1))) (PreH11 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il i (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH16 : (i ≠ (0 : Int))) ,
  (((ifac + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Z.rem ((Znth (i - i) il (0 : Int)) * i) 998244853)))
  ** (int64Array.seg ifac i (N + 1) il)
|--
  EX il_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = ((N + 1) - (i - 1))) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (i - 1) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - (i - 1)))) -> (((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg ifac (i - 1) (N + 1) il_2)
)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (N = (n + m))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= N)) (PreH10 : (((@Zlength Int) (fl)) = (N + 1))) (PreH11 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il i (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH16 : (i = (0 : Int))) ,
  (int64Array.full retval_2 ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl : (List Int), EX dl : (List Int),
  “ (N = (n + m)) ” &&
  “ ((m + 1) = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * (m + 1))) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * (m + 1))) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int))) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full retval ((n + 1) * (m + 1)) kl)
  ** (int64Array.full retval_2 ((n + 1) * (m + 1)) dl)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (ifac : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (N = (n + m))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= N)) (PreH10 : (((@Zlength Int) (fl)) = (N + 1))) (PreH11 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il i (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH16 : (i = (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
|--
  EX il_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))) = ((n + 1) * (m + 1))) ” &&
  “ (((@Zlength Int) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))) = ((n + 1) * (m + 1))) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((((0 : Int) <= ((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))) < 998244853))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))) = 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * (m + 1)))) -> (((@Znth Int) (j) (((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1))))) ((0 : Int))) = (0 : Int))) ”
  &&  (int64Array.full ifac (N + 1) il_2)
)

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl)))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ ((0 : Int) <= (y + 1)) ” &&
  “ ((y + 1) <= (m + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (y + 1))) -> (((@Znth Int) (j) (kl_2) ((0 : Int))) = 1)) ” &&
  “ forall (j : Int), ((((y + 1) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl_2) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl_2) ((0 : Int))) = (0 : Int))) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  TT && emp 
|--
  “ forall (j : Int), ((((y + 1) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (y + 1))) -> (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) = 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((((0 : Int) * (m + 1)) + y)) (1) (kl)))) = ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  forall (j : Int), ((((y + 1) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) = (0 : Int)))

noncomputable def solver_entail_wit_6_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < (y + 1))) -> (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) = 1))

noncomputable def solver_entail_wit_6_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) ((((0 : Int) * W) + y)) (1) (kl))) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))

noncomputable def solver_entail_wit_6_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (((@Zlength Int) (((@replace_Znth Int) ((((0 : Int) * (m + 1)) + y)) (1) (kl)))) = ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (P080Tables n m 1 (0 : Int) kl_2 dl_2) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  TT && emp 
|--
  “ (P080Tables n m 1 (0 : Int) kl dl) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (P080Tables n m 1 (0 : Int) kl dl)

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= n)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= (n + 1))) (PreH18 : (P080Tables n m x (0 : Int) kl dl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= (x * W)) ” &&
  “ ((x * W) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (x <= n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (x >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (N >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (x <= n)) (PreH12 : (N = (n + m))) (PreH13 : (W = (m + 1))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 2000)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= 2000)) (PreH18 : (((@Zlength Int) (fl)) = (N + 1))) (PreH19 : (((@Zlength Int) (il)) = (N + 1))) (PreH20 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH21 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH22 : (P080Factorials fl (N + 1))) (PreH23 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH26 : (1 <= x)) (PreH27 : (x <= (n + 1))) (PreH28 : (P080Tables n m x (0 : Int) kl dl)) ,
  TT && emp 
|--
  “ ((x * (m + 1)) < ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (W <= INT_MAX)) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (x >= INT_MIN)) (PreH7 : (W >= INT_MIN)) (PreH8 : (N >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (x <= n)) (PreH12 : (N = (n + m))) (PreH13 : (W = (m + 1))) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 2000)) (PreH16 : ((0 : Int) <= m)) (PreH17 : (m <= 2000)) (PreH18 : (((@Zlength Int) (fl)) = (N + 1))) (PreH19 : (((@Zlength Int) (il)) = (N + 1))) (PreH20 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH21 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH22 : (P080Factorials fl (N + 1))) (PreH23 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH24 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH26 : (1 <= x)) (PreH27 : (x <= (n + 1))) (PreH28 : (P080Tables n m x (0 : Int) kl dl)) ,
  ((x * (m + 1)) < ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl)))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (m + 1)) ” &&
  “ (P080Tables n m x 1 kl_2 dl_2) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  TT && emp 
|--
  “ (P080Tables n m x 1 kl ((@replace_Znth Int) (((x * (m + 1)) + (0 : Int))) (x) (dl))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl))) ((0 : Int))) < 998244853))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + (0 : Int))) (x) (dl)))) = ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  (P080Tables n m x 1 kl ((@replace_Znth Int) (((x * (m + 1)) + (0 : Int))) (x) (dl)))

noncomputable def solver_entail_wit_9_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + (0 : Int))) (x) (dl))) ((0 : Int))) < 998244853)))

noncomputable def solver_entail_wit_9_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + (0 : Int))) (x) (dl)))) = ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "y" ) )) # Int |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (N <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  TT && emp 
|--
  “ (((x * (m + 1)) + (y - 1)) < ((n + 1) * (m + 1))) ” &&
  “ ((((x - 1) * (m + 1)) + y) < ((n + 1) * (m + 1))) ” &&
  “ (((x * (m + 1)) + y) < ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (N <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  (((x * (m + 1)) + (y - 1)) < ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_10_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (N <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  ((((x - 1) * (m + 1)) + y) < ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_10_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (W <= INT_MAX)) (PreH4 : (N <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (W >= INT_MIN)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (y <= m)) (PreH14 : (N = (n + m))) (PreH15 : (W = (m + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 2000)) (PreH18 : ((0 : Int) <= m)) (PreH19 : (m <= 2000)) (PreH20 : (((@Zlength Int) (fl)) = (N + 1))) (PreH21 : (((@Zlength Int) (il)) = (N + 1))) (PreH22 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH23 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH24 : (P080Factorials fl (N + 1))) (PreH25 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH28 : (1 <= x)) (PreH29 : (x <= n)) (PreH30 : (1 <= y)) (PreH31 : (y <= (m + 1))) (PreH32 : (P080Tables n m x y kl dl)) ,
  (((x * (m + 1)) + y) < ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_11_1 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= (y + 1)) ” &&
  “ ((y + 1) <= (m + 1)) ” &&
  “ (P080Tables n m x (y + 1) kl_2 dl_2) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  TT && emp 
|--
  “ (P080Tables n m x (y + 1) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl))) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))) < 998244853))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))) = ((n + 1) * (m + 1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))) = ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (P080Tables n m x (y + 1) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))

noncomputable def solver_entail_wit_11_1_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl))) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))) < 998244853)))

noncomputable def solver_entail_wit_11_1_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))) = ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_11_1_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Znth (((x - 1) * (m + 1)) + y) kl (0 : Int)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))) = ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_11_2 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= (y + 1)) ” &&
  “ ((y + 1) <= (m + 1)) ” &&
  “ (P080Tables n m x (y + 1) kl_2 dl_2) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  TT && emp 
|--
  “ (P080Tables n m x (y + 1) kl ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))) < 998244853))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))) = ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (P080Tables n m x (y + 1) kl ((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))

noncomputable def solver_entail_wit_11_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * W) + y) dl (0 : Int))) + (Znth ((x * W) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl))) ((0 : Int))) < 998244853)))

noncomputable def solver_entail_wit_11_2_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((x * (m + 1)) + y)) ((Z.rem ((Z.rem (((((Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth y il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - y) il (0 : Int))) 998244853) + (Znth (((x - 1) * (m + 1)) + y) dl (0 : Int))) + (Znth ((x * (m + 1)) + (y - 1)) dl (0 : Int))) - (Z.rem ((Z.rem ((Znth ((x + y) - 1) fl (0 : Int)) * (Znth x il (0 : Int))) 998244853) * (Znth (((x + y) - 1) - x) il (0 : Int))) 998244853)) + (Znth ((x * (m + 1)) + (y - 1)) kl (0 : Int))) 998244853) + 998244853) 998244853)) (dl)))) = ((n + 1) * (m + 1)))

noncomputable def solver_entail_wit_12 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  EX fl_2 : (List Int), EX il_2 : (List Int), EX kl_2 : (List Int), EX dl_2 : (List Int),
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il_2)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl_2)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl_2)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl_2 (N + 1)) ” &&
  “ (P080InverseFactorials il_2 (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (il_2) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl_2) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl_2) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl_2) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl_2) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= (x + 1)) ” &&
  “ ((x + 1) <= (n + 1)) ” &&
  “ (P080Tables n m (x + 1) (0 : Int) kl_2 dl_2) ”
  &&  (int64Array.full fac (N + 1) fl_2)
  ** (int64Array.full ifac (N + 1) il_2)
  ** (int64Array.full K ((n + 1) * W) kl_2)
  ** (int64Array.full D ((n + 1) * W) dl_2)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  TT && emp 
|--
  “ (P080Tables n m (x + 1) (0 : Int) kl dl) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) ,
forall (PreH1 : (y > m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= n)) (PreH18 : (1 <= y)) (PreH19 : (y <= (m + 1))) (PreH20 : (P080Tables n m x y kl dl)) ,
  (P080Tables n m (x + 1) (0 : Int) kl dl)

noncomputable def solver_entail_wit_13 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x > n)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : (1 <= x)) (PreH17 : (x <= (n + 1))) (PreH18 : (P080Tables n m x (0 : Int) kl dl)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "W" ) )) # Int |-> (W))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** (int64Array.full fac (N + 1) fl)
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.full ifac (N + 1) il)
  ** ((( &( "K" ) )) # Ptr |-> (K))
  ** (int64Array.full K ((n + 1) * W) kl)
  ** ((( &( "D" ) )) # Ptr |-> (D))
  ** (int64Array.full D ((n + 1) * W) dl)
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : (W <= INT_MAX)) (PreH2 : (N <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (W >= INT_MIN)) (PreH6 : (N >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (x > n)) (PreH10 : (N = (n + m))) (PreH11 : (W = (m + 1))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 2000)) (PreH14 : ((0 : Int) <= m)) (PreH15 : (m <= 2000)) (PreH16 : (((@Zlength Int) (fl)) = (N + 1))) (PreH17 : (((@Zlength Int) (il)) = (N + 1))) (PreH18 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH19 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH20 : (P080Factorials fl (N + 1))) (PreH21 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH24 : (1 <= x)) (PreH25 : (x <= (n + 1))) (PreH26 : (P080Tables n m x (0 : Int) kl dl)) ,
  TT && emp 
|--
  “ (((n * (m + 1)) + m) < ((n + 1) * (m + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_13_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : (W <= INT_MAX)) (PreH2 : (N <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (W >= INT_MIN)) (PreH6 : (N >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (x > n)) (PreH10 : (N = (n + m))) (PreH11 : (W = (m + 1))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 2000)) (PreH14 : ((0 : Int) <= m)) (PreH15 : (m <= 2000)) (PreH16 : (((@Zlength Int) (fl)) = (N + 1))) (PreH17 : (((@Zlength Int) (il)) = (N + 1))) (PreH18 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH19 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH20 : (P080Factorials fl (N + 1))) (PreH21 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH24 : (1 <= x)) (PreH25 : (x <= (n + 1))) (PreH26 : (P080Tables n m x (0 : Int) kl dl)) ,
  (((n * (m + 1)) + m) < ((n + 1) * (m + 1)))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib.Spec  n m (Znth ((n * W) + m) dl (0 : Int))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib.Spec  n m (Znth ((n * (m + 1)) + m) dl (0 : Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_lib.Spec  n m (Znth ((n * (m + 1)) + m) dl (0 : Int)))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) ,
  (int64Array.undef_full retval ((n + m) + 1))
|--
  “ ((0 : Int) <= ((n + m) + 1)) ” &&
  “ ((((n + m) + 1) * sizeof(INT64)) = (((n + m) + 1) * sizeof(INT64))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ”
  &&  (int64Array.undef_full retval ((n + m) + 1))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (m : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 2000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= ((n + m) + 1)) ” &&
  “ ((((n + m) + 1) * sizeof(INT64)) = (((n + m) + 1) * sizeof(INT64))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ”
  &&  emp

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (m : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) ,
  (int64Array.undef_full retval_2 ((n + m) + 1))
  ** (int64Array.undef_full retval ((n + m) + 1))
|--
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ”
  &&  (((retval + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg retval 1 ((n + m) + 1))
  ** (int64Array.undef_full retval_2 ((n + m) + 1))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (i <= N) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (((fac + ((i - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((i - 1) - (0 : Int)) fl (0 : Int))))
  ** (int64Array.missing_i fac (i - 1) (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** (int64Array.undef_full ifac (N + 1))

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i <= N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (i <= N) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (((fac + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg fac (i + 1) (N + 1))
  ** (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_full ifac (N + 1))

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_seg fac i (N + 1))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (i > N) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (((fac + (N * sizeof(INT64)))) # Int64 |-> ((Znth (N - (0 : Int)) fl (0 : Int))))
  ** (int64Array.missing_i fac N (0 : Int) i fl)
  ** (int64Array.undef_full ifac (N + 1))

noncomputable def solver_partial_solve_wit_7_pure : Prop :=
  (
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((Znth ((n + m) - (0 : Int)) fl (0 : Int)) < 998244853) ” &&
  “ ((0 : Int) <= (Znth ((n + m) - (0 : Int)) fl (0 : Int))) ”
) ∨
(
forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i > N)) (PreH8 : (N = (n + m))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 2000)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= 2000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (N + 1))) (PreH15 : (((@Zlength Int) (fl)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((0 : Int) <= (Znth ((n + m) - (0 : Int)) fl (0 : Int))) ” &&
  “ ((Znth ((n + m) - (0 : Int)) fl (0 : Int)) < 998244853) ”
)

noncomputable def solver_partial_solve_wit_7_pure_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i > N)) (PreH8 : (N = (n + m))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 2000)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= 2000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (N + 1))) (PreH15 : (((@Zlength Int) (fl)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((0 : Int) <= (Znth ((n + m) - (0 : Int)) fl (0 : Int))) ”

noncomputable def solver_partial_solve_wit_7_pure_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i > N)) (PreH8 : (N = (n + m))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 2000)) (PreH11 : ((0 : Int) <= m)) (PreH12 : (m <= 2000)) (PreH13 : (1 <= i)) (PreH14 : (i <= (N + 1))) (PreH15 : (((@Zlength Int) (fl)) = i)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "N" ) )) # Int |-> (N))
  ** ((( &( "fac" ) )) # Ptr |-> (fac))
  ** ((( &( "ifac" ) )) # Ptr |-> (ifac))
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((Znth ((n + m) - (0 : Int)) fl (0 : Int)) < 998244853) ”

noncomputable def solver_partial_solve_wit_7_aux : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (i > N)) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : (1 <= i)) (PreH8 : (i <= (N + 1))) (PreH9 : (((@Zlength Int) (fl)) = i)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ ((0 : Int) <= (Znth (N - (0 : Int)) fl (0 : Int))) ” &&
  “ ((Znth (N - (0 : Int)) fl (0 : Int)) < 998244853) ” &&
  “ ((0 : Int) <= (998244853 - 2)) ” &&
  “ ((998244853 - 2) <= 998244853) ” &&
  “ (i > N) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_full ifac (N + 1))

noncomputable def solver_partial_solve_wit_7 : Prop := solver_partial_solve_wit_7_pure -> solver_partial_solve_wit_7_aux

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.rem (Z.pow ((Znth (N - (0 : Int)) fl (0 : Int))) ((998244853 - 2))) 998244853))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval < 998244853)) (PreH4 : (i > N)) (PreH5 : (N = (n + m))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 2000)) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 2000)) (PreH10 : (1 <= i)) (PreH11 : (i <= (N + 1))) (PreH12 : (((@Zlength Int) (fl)) = i)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) ,
  (int64Array.seg fac (0 : Int) i fl)
  ** (int64Array.undef_full ifac (N + 1))
|--
  “ (retval = (Z.rem (Z.pow ((Znth (N - (0 : Int)) fl (0 : Int))) ((998244853 - 2))) 998244853)) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval < 998244853) ” &&
  “ (i > N) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (N + 1)) ” &&
  “ (((@Zlength Int) (fl)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (((((@Znth Int) (j) (fl) ((0 : Int))) = (Z.rem (P080Factorial (j)) 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int))))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ”
  &&  (((ifac + (N * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i ifac N (0 : Int) (N + 1))
  ** (int64Array.seg fac (0 : Int) i fl)

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - i)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il i (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ (i ≠ (0 : Int)) ”
  &&  (((ifac + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - i) il (0 : Int))))
  ** (int64Array.missing_i ifac i i (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.undef_seg ifac (0 : Int) i)

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i ≠ (0 : Int))) ,
  (int64Array.seg ifac i (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.undef_seg ifac (0 : Int) i)
|--
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - i)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il i (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ (i ≠ (0 : Int)) ”
  &&  (((ifac + ((i - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_missing_i ifac (i - 1) (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (N = (n + m))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 2000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= N)) (PreH9 : (((@Zlength Int) (fl)) = (N + 1))) (PreH10 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH11 : (P080Factorials fl (N + 1))) (PreH12 : (P080InverseFactorials il i (N + 1))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : (i = (0 : Int))) ,
  (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((0 : Int) <= ((n + 1) * (m + 1))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - i)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il i (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ (i = (0 : Int)) ”
  &&  (int64Array.full retval ((n + 1) * (m + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (m + 1)))))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.seg ifac i (N + 1) il)

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (N : Int) (i : Int) (fac : Int) (ifac : Int) ,
forall (PreH1 : (N = (n + m))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 2000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= N)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = ((N + 1) - i))) (PreH10 : (P080Factorials fl (N + 1))) (PreH11 : (P080InverseFactorials il i (N + 1))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH14 : (i = (0 : Int))) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.undef_seg ifac (0 : Int) i)
  ** (int64Array.seg ifac i (N + 1) il)
|--
  “ ((0 : Int) <= ((n + 1) * (m + 1))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (N = (n + m)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= N) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = ((N + 1) - i)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il i (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((N + 1) - i))) -> (((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int)))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ (i = (0 : Int)) ”
  &&  (int64Array.full fac (N + 1) fl)
  ** (int64Array.seg ifac i (N + 1) il)

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= m)) (PreH2 : (N = (n + m))) (PreH3 : (W = (m + 1))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 2000)) (PreH6 : ((0 : Int) <= m)) (PreH7 : (m <= 2000)) (PreH8 : (((@Zlength Int) (fl)) = (N + 1))) (PreH9 : (((@Zlength Int) (il)) = (N + 1))) (PreH10 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH11 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH12 : (P080Factorials fl (N + 1))) (PreH13 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH16 : ((0 : Int) <= y)) (PreH17 : (y <= (m + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1))) (PreH19 : forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int)))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int)))) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ ((0 : Int) <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < y)) -> (((@Znth Int) (j) (kl) ((0 : Int))) = 1)) ” &&
  “ forall (j : Int), (((y <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (kl) ((0 : Int))) = (0 : Int))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((@Znth Int) (j) (dl) ((0 : Int))) = (0 : Int))) ”
  &&  (((K + ((((0 : Int) * W) + y) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i K (((0 : Int) * W) + y) (0 : Int) ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= (x * W))) (PreH2 : ((x * W) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (N >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (x <= n)) (PreH8 : (N = (n + m))) (PreH9 : (W = (m + 1))) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 2000)) (PreH12 : ((0 : Int) <= m)) (PreH13 : (m <= 2000)) (PreH14 : (((@Zlength Int) (fl)) = (N + 1))) (PreH15 : (((@Zlength Int) (il)) = (N + 1))) (PreH16 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH17 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH18 : (P080Factorials fl (N + 1))) (PreH19 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH21 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH22 : (1 <= x)) (PreH23 : (x <= (n + 1))) (PreH24 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= (x * W)) ” &&
  “ ((x * W) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (x <= n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (((D + (((x * W) + (0 : Int)) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i D ((x * W) + (0 : Int)) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((K + ((((x - 1) * W) + y) * sizeof(INT64)))) # Int64 |-> ((Znth (((x - 1) * W) + y) kl (0 : Int))))
  ** (int64Array.missing_i K (((x - 1) * W) + y) (0 : Int) ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_16 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((K + (((x * W) + (y - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth ((x * W) + (y - 1)) kl (0 : Int))))
  ** (int64Array.missing_i K ((x * W) + (y - 1)) (0 : Int) ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_17 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : ((0 : Int) <= ((x * W) + y))) (PreH3 : (((x * W) + y) < ((n + 1) * W))) (PreH4 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH5 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH7 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH8 : (N <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (N >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (y <= m)) (PreH13 : (N = (n + m))) (PreH14 : (W = (m + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 2000)) (PreH17 : ((0 : Int) <= m)) (PreH18 : (m <= 2000)) (PreH19 : (((@Zlength Int) (fl)) = (N + 1))) (PreH20 : (((@Zlength Int) (il)) = (N + 1))) (PreH21 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH22 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH23 : (P080Factorials fl (N + 1))) (PreH24 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH25 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH26 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH27 : (1 <= x)) (PreH28 : (x <= n)) (PreH29 : (1 <= y)) (PreH30 : (y <= (m + 1))) (PreH31 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((K + (((x * W) + y) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i K ((x * W) + y) (0 : Int) ((n + 1) * W) kl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_18 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((fac + (((x + y) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((x + y) - 1) fl (0 : Int))))
  ** (int64Array.missing_i fac ((x + y) - 1) (0 : Int) (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_19 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + (y * sizeof(INT64)))) # Int64 |-> ((Znth y il (0 : Int))))
  ** (int64Array.missing_i ifac y (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_20 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + ((((x + y) - 1) - y) * sizeof(INT64)))) # Int64 |-> ((Znth (((x + y) - 1) - y) il (0 : Int))))
  ** (int64Array.missing_i ifac (((x + y) - 1) - y) (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_21 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + ((((x - 1) * W) + y) * sizeof(INT64)))) # Int64 |-> ((Znth (((x - 1) * W) + y) dl (0 : Int))))
  ** (int64Array.missing_i D (((x - 1) * W) + y) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))

noncomputable def solver_partial_solve_wit_22 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x <= y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + (((x * W) + (y - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth ((x * W) + (y - 1)) dl (0 : Int))))
  ** (int64Array.missing_i D ((x * W) + (y - 1)) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))

noncomputable def solver_partial_solve_wit_23 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((fac + (((x + y) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((x + y) - 1) fl (0 : Int))))
  ** (int64Array.missing_i fac ((x + y) - 1) (0 : Int) (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))

noncomputable def solver_partial_solve_wit_24 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + (x * sizeof(INT64)))) # Int64 |-> ((Znth x il (0 : Int))))
  ** (int64Array.missing_i ifac x (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))

noncomputable def solver_partial_solve_wit_25 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + ((((x + y) - 1) - x) * sizeof(INT64)))) # Int64 |-> ((Znth (((x + y) - 1) - x) il (0 : Int))))
  ** (int64Array.missing_i ifac (((x + y) - 1) - x) (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))

noncomputable def solver_partial_solve_wit_26 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((K + (((x * W) + (y - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth ((x * W) + (y - 1)) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)) (0 : Int))))
  ** (int64Array.missing_i K ((x * W) + (y - 1)) (0 : Int) ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_27 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((fac + (((x + y) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((x + y) - 1) fl (0 : Int))))
  ** (int64Array.missing_i fac ((x + y) - 1) (0 : Int) (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_28 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + (y * sizeof(INT64)))) # Int64 |-> ((Znth y il (0 : Int))))
  ** (int64Array.missing_i ifac y (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_29 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + ((((x + y) - 1) - y) * sizeof(INT64)))) # Int64 |-> ((Znth (((x + y) - 1) - y) il (0 : Int))))
  ** (int64Array.missing_i ifac (((x + y) - 1) - y) (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_30 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + ((((x - 1) * W) + y) * sizeof(INT64)))) # Int64 |-> ((Znth (((x - 1) * W) + y) dl (0 : Int))))
  ** (int64Array.missing_i D (((x - 1) * W) + y) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_31 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (y <= ((x + y) - 1))) (PreH2 : (y >= (0 : Int))) (PreH3 : (x > y)) (PreH4 : ((0 : Int) <= ((x * W) + y))) (PreH5 : (((x * W) + y) < ((n + 1) * W))) (PreH6 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH7 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH9 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH10 : (N <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (N >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (y <= m)) (PreH15 : (N = (n + m))) (PreH16 : (W = (m + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 2000)) (PreH19 : ((0 : Int) <= m)) (PreH20 : (m <= 2000)) (PreH21 : (((@Zlength Int) (fl)) = (N + 1))) (PreH22 : (((@Zlength Int) (il)) = (N + 1))) (PreH23 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH24 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH25 : (P080Factorials fl (N + 1))) (PreH26 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH27 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH28 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH29 : (1 <= x)) (PreH30 : (x <= n)) (PreH31 : (1 <= y)) (PreH32 : (y <= (m + 1))) (PreH33 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + (((x * W) + (y - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth ((x * W) + (y - 1)) dl (0 : Int))))
  ** (int64Array.missing_i D ((x * W) + (y - 1)) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_32 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((fac + (((x + y) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((x + y) - 1) fl (0 : Int))))
  ** (int64Array.missing_i fac ((x + y) - 1) (0 : Int) (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_33 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + (x * sizeof(INT64)))) # Int64 |-> ((Znth x il (0 : Int))))
  ** (int64Array.missing_i ifac x (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_34 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((ifac + ((((x + y) - 1) - x) * sizeof(INT64)))) # Int64 |-> ((Znth (((x + y) - 1) - x) il (0 : Int))))
  ** (int64Array.missing_i ifac (((x + y) - 1) - x) (0 : Int) (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_35 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((K + (((x * W) + (y - 1)) * sizeof(INT64)))) # Int64 |-> ((Znth ((x * W) + (y - 1)) kl (0 : Int))))
  ** (int64Array.missing_i K ((x * W) + (y - 1)) (0 : Int) ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_36 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x <= y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x <= y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + (((x * W) + y) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i D ((x * W) + y) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) ((@replace_Znth Int) (((x * W) + y)) ((Z.rem ((Znth (((x - 1) * W) + y) kl (0 : Int)) + (Znth ((x * W) + (y - 1)) kl (0 : Int))) 998244853)) (kl)))
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)

noncomputable def solver_partial_solve_wit_37 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (y : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : (x <= ((x + y) - 1))) (PreH2 : (x >= (0 : Int))) (PreH3 : (y <= ((x + y) - 1))) (PreH4 : (y >= (0 : Int))) (PreH5 : (x > y)) (PreH6 : ((0 : Int) <= ((x * W) + y))) (PreH7 : (((x * W) + y) < ((n + 1) * W))) (PreH8 : ((0 : Int) <= (((x - 1) * W) + y))) (PreH9 : ((((x - 1) * W) + y) < ((n + 1) * W))) (PreH10 : ((0 : Int) <= ((x * W) + (y - 1)))) (PreH11 : (((x * W) + (y - 1)) < ((n + 1) * W))) (PreH12 : (N <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (N >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (y <= m)) (PreH17 : (N = (n + m))) (PreH18 : (W = (m + 1))) (PreH19 : ((0 : Int) <= n)) (PreH20 : (n <= 2000)) (PreH21 : ((0 : Int) <= m)) (PreH22 : (m <= 2000)) (PreH23 : (((@Zlength Int) (fl)) = (N + 1))) (PreH24 : (((@Zlength Int) (il)) = (N + 1))) (PreH25 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH26 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH27 : (P080Factorials fl (N + 1))) (PreH28 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH29 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH30 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH31 : (1 <= x)) (PreH32 : (x <= n)) (PreH33 : (1 <= y)) (PreH34 : (y <= (m + 1))) (PreH35 : (P080Tables n m x y kl dl)) ,
  (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ (x <= ((x + y) - 1)) ” &&
  “ (x >= (0 : Int)) ” &&
  “ (y <= ((x + y) - 1)) ” &&
  “ (y >= (0 : Int)) ” &&
  “ (x > y) ” &&
  “ ((0 : Int) <= ((x * W) + y)) ” &&
  “ (((x * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= (((x - 1) * W) + y)) ” &&
  “ ((((x - 1) * W) + y) < ((n + 1) * W)) ” &&
  “ ((0 : Int) <= ((x * W) + (y - 1))) ” &&
  “ (((x * W) + (y - 1)) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (m <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (m >= INT_MIN) ” &&
  “ (y <= m) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= n) ” &&
  “ (1 <= y) ” &&
  “ (y <= (m + 1)) ” &&
  “ (P080Tables n m x y kl dl) ”
  &&  (((D + (((x * W) + y) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i D ((x * W) + y) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full fac (N + 1) fl)

noncomputable def solver_partial_solve_wit_38 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
  ** (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (((D + (((n * W) + m) * sizeof(INT64)))) # Int64 |-> ((Znth ((n * W) + m) dl (0 : Int))))
  ** (int64Array.missing_i D ((n * W) + m) (0 : Int) ((n + 1) * W) dl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_39 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (fac : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full fac (N + 1) fl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (int64Array.full fac ((n + m) + 1) fl)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_40 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (ifac : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full ifac (N + 1) il)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (int64Array.full ifac ((n + m) + 1) il)
  ** (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)

noncomputable def solver_partial_solve_wit_41 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (K : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
  ** (int64Array.full K ((n + 1) * W) kl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (int64Array.full K ((n + 1) * (m + 1)) kl)
  ** (int64Array.full D ((n + 1) * W) dl)

noncomputable def solver_partial_solve_wit_42 : Prop :=
  forall (n : Int) (m : Int) (fl : (List Int)) (il : (List Int)) (kl : (List Int)) (dl : (List Int)) (N : Int) (W : Int) (x : Int) (D : Int) ,
forall (PreH1 : ((0 : Int) <= ((n * W) + m))) (PreH2 : (((n * W) + m) < ((n + 1) * W))) (PreH3 : (N <= INT_MAX)) (PreH4 : (N >= INT_MIN)) (PreH5 : (x > n)) (PreH6 : (N = (n + m))) (PreH7 : (W = (m + 1))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 2000)) (PreH10 : ((0 : Int) <= m)) (PreH11 : (m <= 2000)) (PreH12 : (((@Zlength Int) (fl)) = (N + 1))) (PreH13 : (((@Zlength Int) (il)) = (N + 1))) (PreH14 : (((@Zlength Int) (kl)) = ((n + 1) * W))) (PreH15 : (((@Zlength Int) (dl)) = ((n + 1) * W))) (PreH16 : (P080Factorials fl (N + 1))) (PreH17 : (P080InverseFactorials il (0 : Int) (N + 1))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853)))) (PreH20 : (1 <= x)) (PreH21 : (x <= (n + 1))) (PreH22 : (P080Tables n m x (0 : Int) kl dl)) ,
  (int64Array.full D ((n + 1) * W) dl)
|--
  “ ((0 : Int) <= ((n * W) + m)) ” &&
  “ (((n * W) + m) < ((n + 1) * W)) ” &&
  “ (N <= INT_MAX) ” &&
  “ (N >= INT_MIN) ” &&
  “ (x > n) ” &&
  “ (N = (n + m)) ” &&
  “ (W = (m + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 2000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000) ” &&
  “ (((@Zlength Int) (fl)) = (N + 1)) ” &&
  “ (((@Zlength Int) (il)) = (N + 1)) ” &&
  “ (((@Zlength Int) (kl)) = ((n + 1) * W)) ” &&
  “ (((@Zlength Int) (dl)) = ((n + 1) * W)) ” &&
  “ (P080Factorials fl (N + 1)) ” &&
  “ (P080InverseFactorials il (0 : Int) (N + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (N + 1))) -> (((((0 : Int) <= ((@Znth Int) (j) (fl) ((0 : Int)))) ∧ (((@Znth Int) (j) (fl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (il) ((0 : Int))))) ∧ (((@Znth Int) (j) (il) ((0 : Int))) < 998244853))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((n + 1) * W))) -> (((((0 : Int) <= ((@Znth Int) (j) (kl) ((0 : Int)))) ∧ (((@Znth Int) (j) (kl) ((0 : Int))) < 998244853)) ∧ ((0 : Int) <= ((@Znth Int) (j) (dl) ((0 : Int))))) ∧ (((@Znth Int) (j) (dl) ((0 : Int))) < 998244853))) ” &&
  “ (1 <= x) ” &&
  “ (x <= (n + 1)) ” &&
  “ (P080Tables n m x (0 : Int) kl dl) ”
  &&  (int64Array.full D ((n + 1) * (m + 1)) dl)


structure VC_Correct : Type where
  proof_of_modpow_safety_wit_1 : modpow_safety_wit_1
  proof_of_modpow_safety_wit_2 : modpow_safety_wit_2
  proof_of_modpow_safety_wit_3 : modpow_safety_wit_3
  proof_of_modpow_safety_wit_4 : modpow_safety_wit_4
  proof_of_modpow_safety_wit_5 : modpow_safety_wit_5
  proof_of_modpow_safety_wit_6 : modpow_safety_wit_6
  proof_of_modpow_safety_wit_7 : modpow_safety_wit_7
  proof_of_modpow_safety_wit_8 : modpow_safety_wit_8
  proof_of_modpow_safety_wit_9 : modpow_safety_wit_9
  proof_of_modpow_safety_wit_10 : modpow_safety_wit_10
  proof_of_modpow_safety_wit_11 : modpow_safety_wit_11
  proof_of_modpow_safety_wit_12 : modpow_safety_wit_12
  proof_of_modpow_safety_wit_13 : modpow_safety_wit_13
  proof_of_modpow_safety_wit_14 : modpow_safety_wit_14
  proof_of_modpow_safety_wit_15 : modpow_safety_wit_15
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
  proof_of_solver_safety_wit_42 : solver_safety_wit_42
  proof_of_solver_safety_wit_43 : solver_safety_wit_43
  proof_of_solver_safety_wit_44 : solver_safety_wit_44
  proof_of_solver_safety_wit_45 : solver_safety_wit_45
  proof_of_solver_safety_wit_46 : solver_safety_wit_46
  proof_of_solver_safety_wit_48 : solver_safety_wit_48
  proof_of_solver_safety_wit_51 : solver_safety_wit_51
  proof_of_solver_safety_wit_53 : solver_safety_wit_53
  proof_of_solver_safety_wit_54 : solver_safety_wit_54
  proof_of_solver_safety_wit_55 : solver_safety_wit_55
  proof_of_solver_safety_wit_56 : solver_safety_wit_56
  proof_of_solver_safety_wit_57 : solver_safety_wit_57
  proof_of_solver_safety_wit_58 : solver_safety_wit_58
  proof_of_solver_safety_wit_59 : solver_safety_wit_59
  proof_of_solver_safety_wit_60 : solver_safety_wit_60
  proof_of_solver_safety_wit_62 : solver_safety_wit_62
  proof_of_solver_safety_wit_63 : solver_safety_wit_63
  proof_of_solver_safety_wit_64 : solver_safety_wit_64
  proof_of_solver_safety_wit_65 : solver_safety_wit_65
  proof_of_solver_safety_wit_67 : solver_safety_wit_67
  proof_of_solver_safety_wit_68 : solver_safety_wit_68
  proof_of_solver_safety_wit_69 : solver_safety_wit_69
  proof_of_solver_safety_wit_70 : solver_safety_wit_70
  proof_of_solver_safety_wit_71 : solver_safety_wit_71
  proof_of_solver_safety_wit_72 : solver_safety_wit_72
  proof_of_solver_safety_wit_73 : solver_safety_wit_73
  proof_of_solver_safety_wit_74 : solver_safety_wit_74
  proof_of_solver_safety_wit_75 : solver_safety_wit_75
  proof_of_solver_safety_wit_76 : solver_safety_wit_76
  proof_of_solver_safety_wit_77 : solver_safety_wit_77
  proof_of_solver_safety_wit_78 : solver_safety_wit_78
  proof_of_solver_safety_wit_79 : solver_safety_wit_79
  proof_of_solver_safety_wit_80 : solver_safety_wit_80
  proof_of_solver_safety_wit_81 : solver_safety_wit_81
  proof_of_solver_safety_wit_83 : solver_safety_wit_83
  proof_of_solver_safety_wit_84 : solver_safety_wit_84
  proof_of_solver_safety_wit_85 : solver_safety_wit_85
  proof_of_solver_safety_wit_86 : solver_safety_wit_86
  proof_of_solver_safety_wit_88 : solver_safety_wit_88
  proof_of_solver_safety_wit_89 : solver_safety_wit_89
  proof_of_solver_safety_wit_90 : solver_safety_wit_90
  proof_of_solver_safety_wit_91 : solver_safety_wit_91
  proof_of_solver_safety_wit_92 : solver_safety_wit_92
  proof_of_solver_safety_wit_93 : solver_safety_wit_93
  proof_of_solver_safety_wit_94 : solver_safety_wit_94
  proof_of_solver_safety_wit_96 : solver_safety_wit_96
  proof_of_solver_safety_wit_99 : solver_safety_wit_99
  proof_of_solver_safety_wit_101 : solver_safety_wit_101
  proof_of_solver_safety_wit_102 : solver_safety_wit_102
  proof_of_solver_safety_wit_103 : solver_safety_wit_103
  proof_of_solver_safety_wit_104 : solver_safety_wit_104
  proof_of_solver_safety_wit_105 : solver_safety_wit_105
  proof_of_solver_safety_wit_106 : solver_safety_wit_106
  proof_of_solver_safety_wit_107 : solver_safety_wit_107
  proof_of_solver_safety_wit_108 : solver_safety_wit_108
  proof_of_solver_safety_wit_110 : solver_safety_wit_110
  proof_of_solver_safety_wit_111 : solver_safety_wit_111
  proof_of_solver_safety_wit_112 : solver_safety_wit_112
  proof_of_solver_safety_wit_113 : solver_safety_wit_113
  proof_of_solver_safety_wit_115 : solver_safety_wit_115
  proof_of_solver_safety_wit_116 : solver_safety_wit_116
  proof_of_solver_safety_wit_117 : solver_safety_wit_117
  proof_of_solver_safety_wit_118 : solver_safety_wit_118
  proof_of_solver_safety_wit_119 : solver_safety_wit_119
  proof_of_solver_safety_wit_120 : solver_safety_wit_120
  proof_of_solver_safety_wit_121 : solver_safety_wit_121
  proof_of_solver_safety_wit_122 : solver_safety_wit_122
  proof_of_solver_safety_wit_123 : solver_safety_wit_123
  proof_of_solver_safety_wit_124 : solver_safety_wit_124
  proof_of_solver_safety_wit_125 : solver_safety_wit_125
  proof_of_solver_safety_wit_126 : solver_safety_wit_126
  proof_of_solver_safety_wit_127 : solver_safety_wit_127
  proof_of_solver_safety_wit_128 : solver_safety_wit_128
  proof_of_solver_safety_wit_129 : solver_safety_wit_129
  proof_of_solver_safety_wit_131 : solver_safety_wit_131
  proof_of_solver_safety_wit_132 : solver_safety_wit_132
  proof_of_solver_safety_wit_133 : solver_safety_wit_133
  proof_of_solver_safety_wit_134 : solver_safety_wit_134
  proof_of_solver_safety_wit_136 : solver_safety_wit_136
  proof_of_solver_safety_wit_137 : solver_safety_wit_137
  proof_of_solver_safety_wit_138 : solver_safety_wit_138
  proof_of_solver_safety_wit_139 : solver_safety_wit_139
  proof_of_solver_safety_wit_140 : solver_safety_wit_140
  proof_of_solver_safety_wit_141 : solver_safety_wit_141
  proof_of_solver_safety_wit_142 : solver_safety_wit_142
  proof_of_solver_safety_wit_143 : solver_safety_wit_143
  proof_of_solver_safety_wit_145 : solver_safety_wit_145
  proof_of_solver_safety_wit_146 : solver_safety_wit_146
  proof_of_solver_safety_wit_147 : solver_safety_wit_147
  proof_of_solver_safety_wit_148 : solver_safety_wit_148
  proof_of_solver_safety_wit_149 : solver_safety_wit_149
  proof_of_solver_safety_wit_151 : solver_safety_wit_151
  proof_of_solver_safety_wit_152 : solver_safety_wit_152
  proof_of_solver_safety_wit_153 : solver_safety_wit_153
  proof_of_solver_safety_wit_154 : solver_safety_wit_154
  proof_of_solver_safety_wit_155 : solver_safety_wit_155
  proof_of_solver_safety_wit_156 : solver_safety_wit_156
  proof_of_solver_safety_wit_157 : solver_safety_wit_157
  proof_of_solver_safety_wit_158 : solver_safety_wit_158
  proof_of_solver_safety_wit_159 : solver_safety_wit_159
  proof_of_solver_safety_wit_160 : solver_safety_wit_160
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
  proof_of_modpow_entail_wit_1 : modpow_entail_wit_1
  proof_of_modpow_entail_wit_2_1 : modpow_entail_wit_2_1
  proof_of_modpow_entail_wit_2_2 : modpow_entail_wit_2_2
  proof_of_modpow_return_wit_1 : modpow_return_wit_1
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_24 : solver_safety_wit_24
  proof_of_solver_safety_wit_41 : solver_safety_wit_41
  proof_of_solver_safety_wit_47 : solver_safety_wit_47
  proof_of_solver_safety_wit_49 : solver_safety_wit_49
  proof_of_solver_safety_wit_50 : solver_safety_wit_50
  proof_of_solver_safety_wit_52 : solver_safety_wit_52
  proof_of_solver_safety_wit_61 : solver_safety_wit_61
  proof_of_solver_safety_wit_66 : solver_safety_wit_66
  proof_of_solver_safety_wit_82 : solver_safety_wit_82
  proof_of_solver_safety_wit_87 : solver_safety_wit_87
  proof_of_solver_safety_wit_95 : solver_safety_wit_95
  proof_of_solver_safety_wit_97 : solver_safety_wit_97
  proof_of_solver_safety_wit_98 : solver_safety_wit_98
  proof_of_solver_safety_wit_100 : solver_safety_wit_100
  proof_of_solver_safety_wit_109 : solver_safety_wit_109
  proof_of_solver_safety_wit_114 : solver_safety_wit_114
  proof_of_solver_safety_wit_130 : solver_safety_wit_130
  proof_of_solver_safety_wit_135 : solver_safety_wit_135
  proof_of_solver_safety_wit_144 : solver_safety_wit_144
  proof_of_solver_safety_wit_150 : solver_safety_wit_150
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1
  proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2
  proof_of_solver_entail_wit_12 : solver_entail_wit_12
  proof_of_solver_entail_wit_13 : solver_entail_wit_13
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_partial_solve_wit_7_pure : solver_partial_solve_wit_7_pure

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P080_1204E_natasha_sasha_and_prefix_sums_goal
