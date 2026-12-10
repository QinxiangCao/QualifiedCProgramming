import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_goal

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

noncomputable def binomial_digit_mod_prime_safety_wit_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > upper)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) ,
  ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ False ”

noncomputable def binomial_digit_mod_prime_safety_wit_2 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= upper)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) ,
  ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ ((upper - lower) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (upper - lower)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_3 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ ((upper - lower) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (upper - lower)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_4 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "numerator" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> ((upper - lower)))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_5 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "numerator" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_6 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "denominator" ) )) # Int |->_)
  ** ((( &( "numerator" ) )) # Int |-> (1))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> ((upper - lower)))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_7 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "denominator" ) )) # Int |->_)
  ** ((( &( "numerator" ) )) # Int |-> (1))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_8 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "denominator" ) )) # Int |-> (1))
  ** ((( &( "numerator" ) )) # Int |-> (1))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> ((upper - lower)))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_9 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "denominator" ) )) # Int |-> (1))
  ** ((( &( "numerator" ) )) # Int |-> (1))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_10 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "factor" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ (((upper - lower_2) + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((upper - lower_2) + i)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_11 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "factor" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ ((upper - lower_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (upper - lower_2)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_12 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "numerator_product" ) )) # Int64 |->_)
  ** ((( &( "factor" ) )) # Int |-> (((upper - lower_2) + i)))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ ((numerator * ((upper - lower_2) + i)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (numerator * ((upper - lower_2) + i))) ”

noncomputable def binomial_digit_mod_prime_safety_wit_13 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "denominator_product" ) )) # Int64 |->_)
  ** ((( &( "numerator_product" ) )) # Int64 |-> ((numerator * ((upper - lower_2) + i))))
  ** ((( &( "factor" ) )) # Int |-> (((upper - lower_2) + i)))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ ((denominator * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (denominator * i)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_14 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "denominator_product" ) )) # Int64 |-> ((denominator * i)))
  ** ((( &( "numerator_product" ) )) # Int64 |-> ((numerator * ((upper - lower_2) + i))))
  ** ((( &( "factor" ) )) # Int |-> (((upper - lower_2) + i)))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ (((numerator * ((upper - lower_2) + i)) ≠ (-9223372036854775808)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_15 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "denominator_product" ) )) # Int64 |-> ((denominator * i)))
  ** ((( &( "numerator_product" ) )) # Int64 |-> ((numerator * ((upper - lower_2) + i))))
  ** ((( &( "factor" ) )) # Int |-> (((upper - lower_2) + i)))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32))))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ (((denominator * i) ≠ (-9223372036854775808)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_16 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32))))
  ** ((( &( "denominator" ) )) # Int |-> ((signed_last_nbits ((Z.rem (denominator * i) prime)) (32))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_17 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "numerator" ) )) # Int |-> ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32))))
  ** ((( &( "denominator" ) )) # Int |-> ((signed_last_nbits ((Z.rem (denominator * i) prime)) (32))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def binomial_digit_mod_prime_safety_wit_18 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "inverse" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ ((prime - 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prime - 2)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_19 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "inverse" ) )) # Int |->_)
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def binomial_digit_mod_prime_safety_wit_20 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) (retval : Int) ,
forall (PreH1 : (ModularPower denominator (prime - 2) prime retval)) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH10 : ((0 : Int) <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1))) (PreH14 : ((0 : Int) <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : ((0 : Int) <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "inverse" ) )) # Int |-> (retval))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ ((numerator * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (numerator * retval)) ”

noncomputable def binomial_digit_mod_prime_safety_wit_21 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) (retval : Int) ,
forall (PreH1 : (ModularPower denominator (prime - 2) prime retval)) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH10 : ((0 : Int) <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1))) (PreH14 : ((0 : Int) <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : ((0 : Int) <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((( &( "answer" ) )) # Int64 |-> ((numerator * retval)))
  ** ((( &( "inverse" ) )) # Int |-> (retval))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower_2))
  ** ((( &( "numerator" ) )) # Int |-> (numerator))
  ** ((( &( "denominator" ) )) # Int |-> (denominator))
|--
  “ (((numerator * retval) ≠ (-9223372036854775808)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def binomial_digit_mod_prime_entail_wit_1_1 : Prop :=
  (
forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  TT && emp 
|--
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= upper) ” &&
  “ (upper < prime) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ ((upper - lower) = ((min (α := Int)) (lower) ((upper - lower)))) ” &&
  “ ((0 : Int) <= (upper - lower)) ” &&
  “ ((upper - lower) <= (upper - (upper - lower))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((upper - lower) + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < prime) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < prime) ” &&
  “ (DigitProductProgress upper (upper - lower) prime 1 1 1) ”
  &&  emp
) ∨
(
forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  TT && emp 
|--
  “ (DigitProductProgress upper (upper - lower) prime 1 1 1) ” &&
  “ ((upper - lower) = ((min (α := Int)) (lower) ((upper - lower)))) ”
  &&  emp
)

noncomputable def binomial_digit_mod_prime_entail_wit_1_1_split_goal_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  (DigitProductProgress upper (upper - lower) prime 1 1 1)

noncomputable def binomial_digit_mod_prime_entail_wit_1_1_split_goal_2 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower > (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  ((upper - lower) = ((min (α := Int)) (lower) ((upper - lower))))

noncomputable def binomial_digit_mod_prime_entail_wit_1_2 : Prop :=
  (
forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  TT && emp 
|--
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= upper) ” &&
  “ (upper < prime) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (lower = ((min (α := Int)) (lower) ((upper - lower)))) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= (upper - lower)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (lower + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < prime) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < prime) ” &&
  “ (DigitProductProgress upper lower prime 1 1 1) ”
  &&  emp
) ∨
(
forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  TT && emp 
|--
  “ (DigitProductProgress upper lower prime 1 1 1) ” &&
  “ (lower = ((min (α := Int)) (lower) ((upper - lower)))) ”
  &&  emp
)

noncomputable def binomial_digit_mod_prime_entail_wit_1_2_split_goal_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  (DigitProductProgress upper lower prime 1 1 1)

noncomputable def binomial_digit_mod_prime_entail_wit_1_2_split_goal_2 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) ,
forall (PreH1 : (lower <= (upper - lower))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) ,
  (lower = ((min (α := Int)) (lower) ((upper - lower))))

noncomputable def binomial_digit_mod_prime_entail_wit_2 : Prop :=
  (
forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  TT && emp 
|--
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= upper) ” &&
  “ (upper < prime) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (lower_2 = ((min (α := Int)) (lower) ((upper - lower)))) ” &&
  “ ((0 : Int) <= lower_2) ” &&
  “ (lower_2 <= (upper - lower_2)) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (lower_2 + 1)) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) < prime) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (denominator * i) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (denominator * i) prime)) (32)) < prime) ” &&
  “ (DigitProductProgress upper lower_2 prime (i + 1) (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) (signed_last_nbits ((Z.rem (denominator * i) prime)) (32))) ”
  &&  emp
) ∨
(
forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  TT && emp 
|--
  “ (DigitProductProgress upper lower_2 prime (i + 1) (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) (signed_last_nbits ((Z.rem (denominator * i) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (denominator * i) prime)) (32)) < prime) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (denominator * i) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) < prime) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32))) ”
  &&  emp
)

noncomputable def binomial_digit_mod_prime_entail_wit_2_split_goal_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  (DigitProductProgress upper lower_2 prime (i + 1) (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) (signed_last_nbits ((Z.rem (denominator * i) prime)) (32)))

noncomputable def binomial_digit_mod_prime_entail_wit_2_split_goal_2 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((signed_last_nbits ((Z.rem (denominator * i) prime)) (32)) < prime)

noncomputable def binomial_digit_mod_prime_entail_wit_2_split_goal_3 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (denominator * i) prime)) (32)))

noncomputable def binomial_digit_mod_prime_entail_wit_2_split_goal_4 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)) < prime)

noncomputable def binomial_digit_mod_prime_entail_wit_2_split_goal_5 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (numerator * ((upper - lower_2) + i)) prime)) (32)))

noncomputable def binomial_digit_mod_prime_return_wit_1 : Prop :=
  (
forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) (retval : Int) ,
forall (PreH1 : (ModularPower denominator (prime - 2) prime retval)) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH10 : ((0 : Int) <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1))) (PreH14 : ((0 : Int) <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : ((0 : Int) <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  TT && emp 
|--
  “ (BinomialDigitResidue upper lower prime (signed_last_nbits ((Z.rem (numerator * retval) prime)) (32))) ”
  &&  emp
) ∨
(
forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) (retval : Int) ,
forall (PreH1 : (ModularPower denominator (prime - 2) prime retval)) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH10 : ((0 : Int) <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1))) (PreH14 : ((0 : Int) <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : ((0 : Int) <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  TT && emp 
|--
  “ (BinomialDigitResidue upper lower prime (signed_last_nbits ((Z.rem (numerator * retval) prime)) (32))) ”
  &&  emp
)

noncomputable def binomial_digit_mod_prime_return_wit_1_split_goal_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) (retval : Int) ,
forall (PreH1 : (ModularPower denominator (prime - 2) prime retval)) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime)) (PreH4 : ((0 : Int) <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH10 : ((0 : Int) <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1))) (PreH14 : ((0 : Int) <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : ((0 : Int) <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  (BinomialDigitResidue upper lower prime (signed_last_nbits ((Z.rem (numerator * retval) prime)) (32)))

noncomputable def binomial_digit_mod_prime_partial_solve_wit_1 : Prop :=
  forall (upper : Int) (lower : Int) (prime : Int) (lower_2 : Int) (i : Int) (numerator : Int) (denominator : Int) ,
forall (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime)) (PreH3 : ((0 : Int) <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = ((min (α := Int)) (lower) ((upper - lower))))) (PreH9 : ((0 : Int) <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1))) (PreH13 : ((0 : Int) <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : ((0 : Int) <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator)) ,
  TT && emp 
|--
  “ ((0 : Int) <= denominator) ” &&
  “ (denominator < prime) ” &&
  “ ((0 : Int) <= (prime - 2)) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (i > lower_2) ” &&
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= upper) ” &&
  “ (upper < prime) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (lower_2 = ((min (α := Int)) (lower) ((upper - lower)))) ” &&
  “ ((0 : Int) <= lower_2) ” &&
  “ (lower_2 <= (upper - lower_2)) ” &&
  “ (1 <= i) ” &&
  “ (i <= (lower_2 + 1)) ” &&
  “ ((0 : Int) <= numerator) ” &&
  “ (numerator < prime) ” &&
  “ ((0 : Int) <= denominator) ” &&
  “ (denominator < prime) ” &&
  “ (DigitProductProgress upper lower_2 prime i numerator denominator) ”
  &&  emp

noncomputable def lucas_theorem_safety_wit_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) ,
  ((( &( "upper" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ ((n + m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + m)) ”

noncomputable def lucas_theorem_safety_wit_2 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "lower" ) )) # Int |-> (n))
  ** ((( &( "upper" ) )) # Int |-> ((n + m)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lucas_theorem_safety_wit_3 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ((0 : Int) <= m)) (PreH3 : (2 <= prime)) (PreH4 : (prime <= 100000)) (PreH5 : (PrimeForLucas prime)) (PreH6 : ((0 : Int) <= lower)) (PreH7 : (lower <= upper)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < prime)) (PreH10 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_4 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (upper <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime)) (PreH7 : ((0 : Int) <= lower)) (PreH8 : (lower <= upper)) (PreH9 : ((0 : Int) <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_5 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (lower > (0 : Int))) (PreH2 : (upper <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ False ”

noncomputable def lucas_theorem_safety_wit_6 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime)) (PreH7 : ((0 : Int) <= lower)) (PreH8 : (lower <= upper)) (PreH9 : ((0 : Int) <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "upper_digit" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((upper ≠ (INT_MIN)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_7 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime)) (PreH7 : ((0 : Int) <= lower)) (PreH8 : (lower <= upper)) (PreH9 : ((0 : Int) <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "lower_digit" ) )) # Int |->_)
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((lower ≠ (INT_MIN)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_8 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) > (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_9 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "product" ) )) # Int64 |->_)
  ** ((( &( "digit_binomial" ) )) # Int |-> (retval))
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (result * retval)) ”

noncomputable def lucas_theorem_safety_wit_10 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "product" ) )) # Int64 |-> ((result * retval)))
  ** ((( &( "digit_binomial" ) )) # Int |-> (retval))
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((result * retval) ≠ (-9223372036854775808)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_11 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "product" ) )) # Int64 |-> ((result * retval)))
  ** ((( &( "digit_binomial" ) )) # Int |-> (retval))
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * retval) prime)) (32))))
|--
  “ ((upper ≠ (INT_MIN)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def lucas_theorem_safety_wit_12 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "product" ) )) # Int64 |-> ((result * retval)))
  ** ((( &( "digit_binomial" ) )) # Int |-> (retval))
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> ((Z.quot upper prime)))
  ** ((( &( "result" ) )) # Int |-> ((signed_last_nbits ((Z.rem (result * retval) prime)) (32))))
|--
  “ ((lower ≠ (INT_MIN)) ∨ (prime ≠ (-1))) ” &&
  “ (prime ≠ (0 : Int)) ”

noncomputable def lucas_theorem_entail_wit_1 : Prop :=
  (
forall (n : Int) (m : Int) (prime : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) ,
  TT && emp 
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= (n + m)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < prime) ” &&
  “ (LucasProgress (n + m) n prime (n + m) n 1) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (prime : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) ,
  TT && emp 
|--
  “ (LucasProgress (n + m) n prime (n + m) n 1) ”
  &&  emp
)

noncomputable def lucas_theorem_entail_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) ,
  (LucasProgress (n + m) n prime (n + m) n 1)

noncomputable def lucas_theorem_entail_wit_2 : Prop :=
  (
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= (Z.quot lower prime)) ” &&
  “ ((Z.quot lower prime) <= (Z.quot upper prime)) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (result * retval) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (result * retval) prime)) (32)) < prime) ” &&
  “ (LucasProgress (n + m) n prime (Z.quot upper prime) (Z.quot lower prime) (signed_last_nbits ((Z.rem (result * retval) prime)) (32))) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (LucasProgress (n + m) n prime (Z.quot upper prime) (Z.quot lower prime) (signed_last_nbits ((Z.rem (result * retval) prime)) (32))) ” &&
  “ ((signed_last_nbits ((Z.rem (result * retval) prime)) (32)) < prime) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.rem (result * retval) prime)) (32))) ” &&
  “ ((Z.quot lower prime) <= (Z.quot upper prime)) ” &&
  “ ((0 : Int) <= (Z.quot lower prime)) ”
  &&  emp
)

noncomputable def lucas_theorem_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  (LucasProgress (n + m) n prime (Z.quot upper prime) (Z.quot lower prime) (signed_last_nbits ((Z.rem (result * retval) prime)) (32)))

noncomputable def lucas_theorem_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((signed_last_nbits ((Z.rem (result * retval) prime)) (32)) < prime)

noncomputable def lucas_theorem_entail_wit_2_split_goal_3 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((0 : Int) <= (signed_last_nbits ((Z.rem (result * retval) prime)) (32)))

noncomputable def lucas_theorem_entail_wit_2_split_goal_4 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((Z.quot lower prime) <= (Z.quot upper prime))

noncomputable def lucas_theorem_entail_wit_2_split_goal_5 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) (retval : Int) ,
forall (PreH1 : (BinomialDigitResidue (Z.rem upper prime) (Z.rem lower prime) prime retval)) (PreH2 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH3 : (upper > (0 : Int))) (PreH4 : ((0 : Int) <= n)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime)) (PreH9 : ((0 : Int) <= lower)) (PreH10 : (lower <= upper)) (PreH11 : ((0 : Int) <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((0 : Int) <= (Z.quot lower prime))

noncomputable def lucas_theorem_return_wit_1 : Prop :=
  (
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (lower <= (0 : Int))) (PreH2 : (upper <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime result) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (lower <= (0 : Int))) (PreH2 : (upper <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime result) ”
  &&  emp
)

noncomputable def lucas_theorem_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (lower <= (0 : Int))) (PreH2 : (upper <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  (LucasBinomialResidue n m prime result)

noncomputable def lucas_theorem_return_wit_2 : Prop :=
  (
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) > (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime (0 : Int)) ”
  &&  emp
) ∨
(
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) > (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime (0 : Int)) ”
  &&  emp
)

noncomputable def lucas_theorem_return_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) > (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  (LucasBinomialResidue n m prime (0 : Int))

noncomputable def lucas_theorem_partial_solve_wit_1_pure : Prop :=
  (
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "digit_binomial" ) )) # Int |->_)
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((Z.rem upper prime) < prime) ” &&
  “ ((0 : Int) <= (Z.rem lower prime)) ”
) ∨
(
forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Z.rem upper prime) <= INT_MAX)) (PreH8 : ((Z.rem lower prime) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Z.rem upper prime) >= INT_MIN)) (PreH16 : ((Z.rem lower prime) >= INT_MIN)) (PreH17 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH18 : (upper > (0 : Int))) (PreH19 : ((0 : Int) <= n)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime)) (PreH24 : ((0 : Int) <= lower)) (PreH25 : (lower <= upper)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "digit_binomial" ) )) # Int |->_)
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= (Z.rem lower prime)) ” &&
  “ ((Z.rem upper prime) < prime) ”
)

noncomputable def lucas_theorem_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Z.rem upper prime) <= INT_MAX)) (PreH8 : ((Z.rem lower prime) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Z.rem upper prime) >= INT_MIN)) (PreH16 : ((Z.rem lower prime) >= INT_MIN)) (PreH17 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH18 : (upper > (0 : Int))) (PreH19 : ((0 : Int) <= n)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime)) (PreH24 : ((0 : Int) <= lower)) (PreH25 : (lower <= upper)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "digit_binomial" ) )) # Int |->_)
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= (Z.rem lower prime)) ”

noncomputable def lucas_theorem_partial_solve_wit_1_pure_split_goal_2 : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Z.rem upper prime) <= INT_MAX)) (PreH8 : ((Z.rem lower prime) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Z.rem upper prime) >= INT_MIN)) (PreH16 : ((Z.rem lower prime) >= INT_MIN)) (PreH17 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH18 : (upper > (0 : Int))) (PreH19 : ((0 : Int) <= n)) (PreH20 : ((0 : Int) <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime)) (PreH24 : ((0 : Int) <= lower)) (PreH25 : (lower <= upper)) (PreH26 : ((0 : Int) <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m) n prime upper lower result)) ,
  ((( &( "digit_binomial" ) )) # Int |->_)
  ** ((( &( "lower_digit" ) )) # Int |-> ((Z.rem lower prime)))
  ** ((( &( "upper_digit" ) )) # Int |-> ((Z.rem upper prime)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "prime" ) )) # Int |-> (prime))
  ** ((( &( "lower" ) )) # Int |-> (lower))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((Z.rem upper prime) < prime) ”

noncomputable def lucas_theorem_partial_solve_wit_1_aux : Prop :=
  forall (n : Int) (m : Int) (prime : Int) (lower : Int) (upper : Int) (result : Int) ,
forall (PreH1 : ((Z.rem lower prime) <= (Z.rem upper prime))) (PreH2 : (upper > (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime)) (PreH8 : ((0 : Int) <= lower)) (PreH9 : (lower <= upper)) (PreH10 : ((0 : Int) <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m) n prime upper lower result)) ,
  TT && emp 
|--
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= (Z.rem lower prime)) ” &&
  “ ((Z.rem lower prime) <= (Z.rem upper prime)) ” &&
  “ ((Z.rem upper prime) < prime) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ ((Z.rem lower prime) <= (Z.rem upper prime)) ” &&
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (2 <= prime) ” &&
  “ (prime <= 100000) ” &&
  “ (PrimeForLucas prime) ” &&
  “ ((0 : Int) <= lower) ” &&
  “ (lower <= upper) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < prime) ” &&
  “ (LucasProgress (n + m) n prime upper lower result) ”
  &&  emp

noncomputable def lucas_theorem_partial_solve_wit_1 : Prop := lucas_theorem_partial_solve_wit_1_pure -> lucas_theorem_partial_solve_wit_1_aux


structure VC_Correct : Type where
  proof_of_binomial_digit_mod_prime_safety_wit_1 : binomial_digit_mod_prime_safety_wit_1
  proof_of_binomial_digit_mod_prime_safety_wit_2 : binomial_digit_mod_prime_safety_wit_2
  proof_of_binomial_digit_mod_prime_safety_wit_3 : binomial_digit_mod_prime_safety_wit_3
  proof_of_binomial_digit_mod_prime_safety_wit_4 : binomial_digit_mod_prime_safety_wit_4
  proof_of_binomial_digit_mod_prime_safety_wit_5 : binomial_digit_mod_prime_safety_wit_5
  proof_of_binomial_digit_mod_prime_safety_wit_6 : binomial_digit_mod_prime_safety_wit_6
  proof_of_binomial_digit_mod_prime_safety_wit_7 : binomial_digit_mod_prime_safety_wit_7
  proof_of_binomial_digit_mod_prime_safety_wit_8 : binomial_digit_mod_prime_safety_wit_8
  proof_of_binomial_digit_mod_prime_safety_wit_9 : binomial_digit_mod_prime_safety_wit_9
  proof_of_binomial_digit_mod_prime_safety_wit_10 : binomial_digit_mod_prime_safety_wit_10
  proof_of_binomial_digit_mod_prime_safety_wit_11 : binomial_digit_mod_prime_safety_wit_11
  proof_of_binomial_digit_mod_prime_safety_wit_12 : binomial_digit_mod_prime_safety_wit_12
  proof_of_binomial_digit_mod_prime_safety_wit_13 : binomial_digit_mod_prime_safety_wit_13
  proof_of_binomial_digit_mod_prime_safety_wit_14 : binomial_digit_mod_prime_safety_wit_14
  proof_of_binomial_digit_mod_prime_safety_wit_15 : binomial_digit_mod_prime_safety_wit_15
  proof_of_binomial_digit_mod_prime_safety_wit_16 : binomial_digit_mod_prime_safety_wit_16
  proof_of_binomial_digit_mod_prime_safety_wit_17 : binomial_digit_mod_prime_safety_wit_17
  proof_of_binomial_digit_mod_prime_safety_wit_18 : binomial_digit_mod_prime_safety_wit_18
  proof_of_binomial_digit_mod_prime_safety_wit_19 : binomial_digit_mod_prime_safety_wit_19
  proof_of_binomial_digit_mod_prime_safety_wit_20 : binomial_digit_mod_prime_safety_wit_20
  proof_of_binomial_digit_mod_prime_safety_wit_21 : binomial_digit_mod_prime_safety_wit_21
  proof_of_binomial_digit_mod_prime_partial_solve_wit_1 : binomial_digit_mod_prime_partial_solve_wit_1
  proof_of_lucas_theorem_safety_wit_1 : lucas_theorem_safety_wit_1
  proof_of_lucas_theorem_safety_wit_2 : lucas_theorem_safety_wit_2
  proof_of_lucas_theorem_safety_wit_3 : lucas_theorem_safety_wit_3
  proof_of_lucas_theorem_safety_wit_4 : lucas_theorem_safety_wit_4
  proof_of_lucas_theorem_safety_wit_5 : lucas_theorem_safety_wit_5
  proof_of_lucas_theorem_safety_wit_6 : lucas_theorem_safety_wit_6
  proof_of_lucas_theorem_safety_wit_7 : lucas_theorem_safety_wit_7
  proof_of_lucas_theorem_safety_wit_8 : lucas_theorem_safety_wit_8
  proof_of_lucas_theorem_safety_wit_9 : lucas_theorem_safety_wit_9
  proof_of_lucas_theorem_safety_wit_10 : lucas_theorem_safety_wit_10
  proof_of_lucas_theorem_safety_wit_11 : lucas_theorem_safety_wit_11
  proof_of_lucas_theorem_safety_wit_12 : lucas_theorem_safety_wit_12
  proof_of_lucas_theorem_partial_solve_wit_1 : lucas_theorem_partial_solve_wit_1
  proof_of_binomial_digit_mod_prime_entail_wit_1_1 : binomial_digit_mod_prime_entail_wit_1_1
  proof_of_binomial_digit_mod_prime_entail_wit_1_2 : binomial_digit_mod_prime_entail_wit_1_2
  proof_of_binomial_digit_mod_prime_entail_wit_2 : binomial_digit_mod_prime_entail_wit_2
  proof_of_binomial_digit_mod_prime_return_wit_1 : binomial_digit_mod_prime_return_wit_1
  proof_of_lucas_theorem_entail_wit_1 : lucas_theorem_entail_wit_1
  proof_of_lucas_theorem_entail_wit_2 : lucas_theorem_entail_wit_2
  proof_of_lucas_theorem_return_wit_1 : lucas_theorem_return_wit_1
  proof_of_lucas_theorem_return_wit_2 : lucas_theorem_return_wit_2
  proof_of_lucas_theorem_partial_solve_wit_1_pure : lucas_theorem_partial_solve_wit_1_pure

end SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_goal
