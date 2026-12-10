import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib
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
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) ,
  ((( &( "best_exp" ) )) # Int |->_)
  ** ((( &( "best_prime" ) )) # Int64 |-> (n))
  ** ((( &( "value" ) )) # Int64 |-> (n))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (out : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) ,
  ((( &( "p" ) )) # Int64 |->_)
  ** ((( &( "best_exp" ) )) # Int |-> (1))
  ** ((( &( "best_prime" ) )) # Int64 |-> (n))
  ** ((( &( "value" ) )) # Int64 |-> (n))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.undef_full out 64)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (2 <= p)) (PreH6 : (p <= 100001)) (PreH7 : ((p * p) <= 1000000000000000000)) (PreH8 : (1 <= best_exp)) (PreH9 : (best_exp <= 64)) (PreH10 : (2 <= best_prime)) (PreH11 : (best_prime <= n)) (PreH12 : (FactorSearchState n value p best_prime best_exp)) (PreH13 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((p * p) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p * p)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((p * p) <= value)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((p * p) <= 1000000000000000000)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : (FactorSearchState n value p best_prime best_exp)) (PreH14 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((value ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((p * p) <= value)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((p * p) <= 1000000000000000000)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : (FactorSearchState n value p best_prime best_exp)) (PreH14 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "e" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (2 <= p)) (PreH6 : (p <= 100001)) (PreH7 : ((0 : Int) <= e)) (PreH8 : (e <= 64)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH14 : (FactorExtractGuard value p e)) (PreH15 : (FactorExtractState n value p e best_prime best_exp)) (PreH16 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((value ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (2 <= p)) (PreH6 : (p <= 100001)) (PreH7 : ((0 : Int) <= e)) (PreH8 : (e <= 64)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH14 : (FactorExtractGuard value p e)) (PreH15 : (FactorExtractState n value p e best_prime best_exp)) (PreH16 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((value ≠ (-9223372036854775808)) ∨ (p ≠ (-1))) ” &&
  “ (p ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> ((Z.quot value p)))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((e + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (e + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> ((Z.quot value p)))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "e" ) )) # Int |-> (e))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e > best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (e))
  ** ((( &( "best_prime" ) )) # Int64 |-> (p))
  ** (int64Array.undef_full out 64)
|--
  “ ((p + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p + 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e > best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (e))
  ** ((( &( "best_prime" ) )) # Int64 |-> (p))
  ** (int64Array.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e <= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((p + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p + 1)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e <= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((p + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (p + 1)) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "p" ) )) # Int64 |-> (p))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (out : Int) (value : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (BestPowerChoice n best_prime best_exp)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "rest" ) )) # Int64 |-> (n))
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** (int64Array.undef_full out 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < best_exp)) (PreH11 : (1 <= rest)) (PreH12 : (rest <= n)) (PreH13 : (BestPowerChoice n best_prime best_exp)) (PreH14 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "rest" ) )) # Int64 |-> (rest))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < best_exp)) (PreH11 : (1 <= rest)) (PreH12 : (rest <= n)) (PreH13 : (BestPowerChoice n best_prime best_exp)) (PreH14 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "rest" ) )) # Int64 |-> (rest))
  ** (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (best_prime :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) 64)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "rest" ) )) # Int64 |-> (rest))
|--
  “ ((rest ≠ (-9223372036854775808)) ∨ (best_prime ≠ (-1))) ” &&
  “ (best_prime ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (best_prime :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) 64)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "rest" ) )) # Int64 |-> ((Z.quot rest best_prime)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (best_prime :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) 64)
  ** ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "rest" ) )) # Int64 |-> ((Z.quot rest best_prime)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "rest" ) )) # Int64 |-> (rest))
  ** (int64Array.seg out (0 : Int) (best_exp - 1) written)
  ** (int64Array.undef_seg out (best_exp - 1) 64)
|--
  “ ((best_exp - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (best_exp - 1)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  ((( &( "n" ) )) # Int64 |-> (n))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "value" ) )) # Int64 |-> (value))
  ** ((( &( "best_exp" ) )) # Int |-> (best_exp))
  ** ((( &( "best_prime" ) )) # Int64 |-> (best_prime))
  ** ((( &( "rest" ) )) # Int64 |-> (rest))
  ** (int64Array.seg out (0 : Int) (best_exp - 1) written)
  ** (int64Array.undef_seg out (best_exp - 1) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) (out : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) ,
  (int64Array.undef_full out 64)
|--
  EX ps : (List Int), EX es : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 100001) ” &&
  “ ((2 * 2) <= 1000000000000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 64) ” &&
  “ (2 <= n) ” &&
  “ (n <= n) ” &&
  “ (FactorSearchState n n 2 n 1) ” &&
  “ (FactorSearchProfile n n 2 n 1 ps es) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) ,
  TT && emp 
|--
  EX ps : (List Int), EX es : (List Int),
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 100001) ” &&
  “ ((2 * 2) <= 1000000000000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 64) ” &&
  “ (n <= n) ” &&
  “ (FactorSearchState n n 2 n 1) ” &&
  “ (FactorSearchProfile n n 2 n 1 ps es) ”
  &&  emp
)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (2 <= p) ” &&
  “ (p <= 100001) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 64) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((Z.rem value p) = (0 : Int))) ” &&
  “ (FactorExtractGuard value p (0 : Int)) ” &&
  “ (FactorExtractState n value p (0 : Int) best_prime best_exp) ” &&
  “ (FactorExtractOrigin n value p (0 : Int) best_prime best_exp ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 64) ” &&
  “ (((0 : Int) = (0 : Int)) -> ((Z.rem value p) = (0 : Int))) ” &&
  “ (FactorExtractGuard value p (0 : Int)) ” &&
  “ (FactorExtractState n value p (0 : Int) best_prime best_exp) ” &&
  “ (FactorExtractOrigin n value p (0 : Int) best_prime best_exp ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= (Z.quot value p)) ” &&
  “ ((Z.quot value p) <= n) ” &&
  “ (2 <= p) ” &&
  “ (p <= 100001) ” &&
  “ ((0 : Int) <= (e + 1)) ” &&
  “ ((e + 1) <= 64) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (((e + 1) = (0 : Int)) -> ((Z.rem (Z.quot value p) p) = (0 : Int))) ” &&
  “ (FactorExtractGuard (Z.quot value p) p (e + 1)) ” &&
  “ (FactorExtractState n (Z.quot value p) p (e + 1) best_prime best_exp) ” &&
  “ (FactorExtractOrigin n (Z.quot value p) p (e + 1) best_prime best_exp ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) = (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= (Z.quot value p)) ” &&
  “ ((Z.quot value p) <= n) ” &&
  “ ((0 : Int) <= (e + 1)) ” &&
  “ ((e + 1) <= 64) ” &&
  “ (((e + 1) = (0 : Int)) -> ((Z.rem (Z.quot value p) p) = (0 : Int))) ” &&
  “ (FactorExtractGuard (Z.quot value p) p (e + 1)) ” &&
  “ (FactorExtractState n (Z.quot value p) p (e + 1) best_prime best_exp) ” &&
  “ (FactorExtractOrigin n (Z.quot value p) p (e + 1) best_prime best_exp ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (2 <= p) ” &&
  “ (p <= 100001) ” &&
  “ (1 <= e) ” &&
  “ (e <= 64) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ ((Z.rem value p) ≠ (0 : Int)) ” &&
  “ (FactorExtractGuard value p e) ” &&
  “ (FactorExtractState n value p e best_prime best_exp) ” &&
  “ (FactorExtractOrigin n value p e best_prime best_exp ps_2 es_2) ” &&
  “ (FactorExtractProfile n value p e best_prime best_exp ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((0 : Int) <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((e = (0 : Int)) -> ((Z.rem value p) = (0 : Int)))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (1 <= e) ” &&
  “ (FactorExtractOrigin n value p e best_prime best_exp ps_2 es_2) ” &&
  “ (FactorExtractProfile n value p e best_prime best_exp ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((p * p) > value)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((p * p) <= 1000000000000000000)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : (FactorSearchState n value p best_prime best_exp)) (PreH14 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((p * p) > value)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((p * p) <= 1000000000000000000)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : (FactorSearchState n value p best_prime best_exp)) (PreH14 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  TT && emp 
|--
  “ (BestPowerChoice n best_prime best_exp) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 : Prop :=
  forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((p * p) > value)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : ((p * p) <= 1000000000000000000)) (PreH9 : (1 <= best_exp)) (PreH10 : (best_exp <= 64)) (PreH11 : (2 <= best_prime)) (PreH12 : (best_prime <= n)) (PreH13 : (FactorSearchState n value p best_prime best_exp)) (PreH14 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  (BestPowerChoice n best_prime best_exp)

noncomputable def solver_entail_wit_6_1 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e > best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (1 <= e) ” &&
  “ (e <= 64) ” &&
  “ (2 <= p) ” &&
  “ (p <= n) ” &&
  “ (FactorSearchState n value (p + 1) p e) ” &&
  “ (FactorSearchProfile n value (p + 1) p e ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e > best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (p <= n) ” &&
  “ (FactorSearchState n value (p + 1) p e) ” &&
  “ (FactorSearchProfile n value (p + 1) p e ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e <= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (FactorSearchState n value (p + 1) best_prime best_exp) ” &&
  “ (FactorSearchProfile n value (p + 1) best_prime best_exp ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (e : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (e <= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (2 <= p)) (PreH7 : (p <= 100001)) (PreH8 : (1 <= e)) (PreH9 : (e <= 64)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : ((Z.rem value p) ≠ (0 : Int))) (PreH15 : (FactorExtractGuard value p e)) (PreH16 : (FactorExtractState n value p e best_prime best_exp)) (PreH17 : (FactorExtractOrigin n value p e best_prime best_exp ps es)) (PreH18 : (FactorExtractProfile n value p e best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (FactorSearchState n value (p + 1) best_prime best_exp) ” &&
  “ (FactorSearchProfile n value (p + 1) best_prime best_exp ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_3 : Prop :=
  (
forall (n : Int) (out : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  (int64Array.undef_full out 64)
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (FactorSearchState n value (p + 1) best_prime best_exp) ” &&
  “ (FactorSearchProfile n value (p + 1) best_prime best_exp ps_2 es_2) ”
  &&  (int64Array.undef_full out 64)
) ∨
(
forall (n : Int) (ps : (List Int)) (es : (List Int)) (value : Int) (p : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : ((Z.rem value p) ≠ (0 : Int))) (PreH2 : ((p * p) <= value)) (PreH3 : (2 <= n)) (PreH4 : (n <= 10000000000)) (PreH5 : (1 <= value)) (PreH6 : (value <= n)) (PreH7 : (2 <= p)) (PreH8 : (p <= 100001)) (PreH9 : ((p * p) <= 1000000000000000000)) (PreH10 : (1 <= best_exp)) (PreH11 : (best_exp <= 64)) (PreH12 : (2 <= best_prime)) (PreH13 : (best_prime <= n)) (PreH14 : (FactorSearchState n value p best_prime best_exp)) (PreH15 : (FactorSearchProfile n value p best_prime best_exp ps es)) ,
  TT && emp 
|--
  EX ps_2 : (List Int), EX es_2 : (List Int),
  “ (2 <= (p + 1)) ” &&
  “ ((p + 1) <= 100001) ” &&
  “ (((p + 1) * (p + 1)) <= 1000000000000000000) ” &&
  “ (FactorSearchState n value (p + 1) best_prime best_exp) ” &&
  “ (FactorSearchProfile n value (p + 1) best_prime best_exp ps_2 es_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_7 : Prop :=
  (
forall (n : Int) (out : Int) (value : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (BestPowerChoice n best_prime best_exp)) ,
  (int64Array.undef_full out 64)
|--
  EX written : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < best_exp) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp (0 : Int) n written) ”
  &&  (int64Array.seg out (0 : Int) (0 : Int) written)
  ** (int64Array.undef_seg out (0 : Int) 64)
) ∨
(
forall (n : Int) (value : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (BestPowerChoice n best_prime best_exp)) ,
  TT && emp 
|--
  “ (OutputPrefixState n best_prime best_exp (0 : Int) n (@List.nil Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 : Prop :=
  forall (n : Int) (value : Int) (best_exp : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (BestPowerChoice n best_prime best_exp)) ,
  (OutputPrefixState n best_prime best_exp (0 : Int) n (@List.nil Int))

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) (i + 1) (written ++ (best_prime :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) 64)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < best_exp) ” &&
  “ (1 <= (Z.quot rest best_prime)) ” &&
  “ ((Z.quot rest best_prime) <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp (i + 1) (Z.quot rest best_prime) written_2) ”
  &&  (int64Array.seg out (0 : Int) (i + 1) written_2)
  ** (int64Array.undef_seg out (i + 1) 64)
) ∨
(
forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  TT && emp 
|--
  “ (OutputPrefixState n best_prime best_exp (i + 1) (Z.quot rest best_prime) (written ++ (best_prime :: (@List.nil Int)))) ” &&
  “ ((Z.quot rest best_prime) <= n) ” &&
  “ (1 <= (Z.quot rest best_prime)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 : Prop :=
  forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (OutputPrefixState n best_prime best_exp (i + 1) (Z.quot rest best_prime) (written ++ (best_prime :: (@List.nil Int))))

noncomputable def solver_entail_wit_8_split_goal_2 : Prop :=
  forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  ((Z.quot rest best_prime) <= n)

noncomputable def solver_entail_wit_8_split_goal_3 : Prop :=
  forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (1 <= (Z.quot rest best_prime))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) >= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i 64)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (1 <= rest) ” &&
  “ (rest <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written_2) ”
  &&  (int64Array.seg out (0 : Int) (best_exp - 1) written_2)
  ** (int64Array.undef_seg out (best_exp - 1) 64)
) ∨
(
forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) >= best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) i written)
|--
  EX written_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (1 <= rest) ” &&
  “ (rest <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written_2) ”
  &&  (int64Array.seg out (0 : Int) (best_exp - 1) written_2)
)

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  (int64Array.seg out (0 : Int) ((best_exp - 1) + 1) (written ++ (rest :: (@List.nil Int))))
  ** (int64Array.undef_seg out ((best_exp - 1) + 1) 64)
|--
  EX result : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (FinalOutputSequence n best_prime best_exp rest result) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n result) ”
  &&  (int64Array.full out best_exp result)
  ** (int64Array.undef_seg out best_exp 64)
) ∨
(
forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n (written ++ (rest :: (@List.nil Int)))) ” &&
  “ (FinalOutputSequence n best_prime best_exp rest (written ++ (rest :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 : Prop :=
  forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n (written ++ (rest :: (@List.nil Int))))

noncomputable def solver_entail_wit_10_split_goal_2 : Prop :=
  forall (n : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  (FinalOutputSequence n best_prime best_exp rest (written ++ (rest :: (@List.nil Int))))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (out : Int) (result : (List Int)) (value : Int) (best_exp : Int) (rest : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (FinalOutputSequence n best_prime best_exp rest result)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n result)) ,
  (int64Array.full out best_exp result)
  ** (int64Array.undef_seg out best_exp 64)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n result_2) ” &&
  “ (best_exp = ((@Zlength Int) (result_2))) ”
  &&  (int64Array.full out best_exp result_2)
  ** (int64Array.undef_seg out best_exp 64)
) ∨
(
forall (n : Int) (result : (List Int)) (value : Int) (best_exp : Int) (rest : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (FinalOutputSequence n best_prime best_exp rest result)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n result)) ,
  TT && emp 
|--
  “ (best_exp = ((@Zlength Int) (result))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (result : (List Int)) (value : Int) (best_exp : Int) (rest : Int) (best_prime : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (FinalOutputSequence n best_prime best_exp rest result)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib.Spec  n result)) ,
  (best_exp = ((@Zlength Int) (result)))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (i : Int) (rest : Int) ,
forall (PreH1 : ((i + 1) < best_exp)) (PreH2 : (2 <= n)) (PreH3 : (n <= 10000000000)) (PreH4 : (1 <= value)) (PreH5 : (value <= n)) (PreH6 : (1 <= best_exp)) (PreH7 : (best_exp <= 64)) (PreH8 : (2 <= best_prime)) (PreH9 : (best_prime <= n)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < best_exp)) (PreH12 : (1 <= rest)) (PreH13 : (rest <= n)) (PreH14 : (BestPowerChoice n best_prime best_exp)) (PreH15 : (OutputPrefixState n best_prime best_exp i rest written)) ,
  (int64Array.seg out (0 : Int) i written)
  ** (int64Array.undef_seg out i 64)
|--
  “ ((i + 1) < best_exp) ” &&
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < best_exp) ” &&
  “ (1 <= rest) ” &&
  “ (rest <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp i rest written) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) 64)
  ** (int64Array.seg out (0 : Int) i written)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (out : Int) (written : (List Int)) (value : Int) (best_exp : Int) (best_prime : Int) (rest : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 10000000000)) (PreH3 : (1 <= value)) (PreH4 : (value <= n)) (PreH5 : (1 <= best_exp)) (PreH6 : (best_exp <= 64)) (PreH7 : (2 <= best_prime)) (PreH8 : (best_prime <= n)) (PreH9 : (1 <= rest)) (PreH10 : (rest <= n)) (PreH11 : (BestPowerChoice n best_prime best_exp)) (PreH12 : (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written)) ,
  (int64Array.seg out (0 : Int) (best_exp - 1) written)
  ** (int64Array.undef_seg out (best_exp - 1) 64)
|--
  “ (2 <= n) ” &&
  “ (n <= 10000000000) ” &&
  “ (1 <= value) ” &&
  “ (value <= n) ” &&
  “ (1 <= best_exp) ” &&
  “ (best_exp <= 64) ” &&
  “ (2 <= best_prime) ” &&
  “ (best_prime <= n) ” &&
  “ (1 <= rest) ” &&
  “ (rest <= n) ” &&
  “ (BestPowerChoice n best_prime best_exp) ” &&
  “ (OutputPrefixState n best_prime best_exp (best_exp - 1) rest written) ”
  &&  (((out + ((best_exp - 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out ((best_exp - 1) + 1) 64)
  ** (int64Array.seg out (0 : Int) (best_exp - 1) written)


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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1
  proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2
  proof_of_solver_entail_wit_6_3 : solver_entail_wit_6_3
  proof_of_solver_entail_wit_7 : solver_entail_wit_7
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_goal
