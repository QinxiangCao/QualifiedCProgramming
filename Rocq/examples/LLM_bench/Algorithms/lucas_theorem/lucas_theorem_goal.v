From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib.
Local Open Scope sac.

Module Specs.
Module lucas_theorem.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as m), (_ as prime))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (PrimeForLucas prime ) ”
  &&  emp))
  (fun '((_ as n), ((_ as m), (_ as prime))) retval =>
  (“ (LucasBinomialResidue n m prime retval ) ”
  &&  emp))
  F.
End lucas_theorem.
Module binomial_digit_mod_prime.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as upper), ((_ as lower), (_ as prime))) =>
  (“ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (upper < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  emp))
  (fun '((_ as upper), ((_ as lower), (_ as prime))) retval =>
  (“ (BinomialDigitResidue upper lower prime retval ) ”
  &&  emp))
  F.
End binomial_digit_mod_prime.
Module modular_power.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) =>
  (“ (0 <= base) ”
  &&  “ (base < modulus) ”
  &&  “ (0 <= exponent) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  emp))
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) retval =>
  (“ (ModularPower base exponent modulus retval ) ”
  &&  emp))
  F.
End modular_power.
End Specs.

Module FnPtrSpec.
Module lucas_theorem.
Definition default : Assertion :=
  func_ptr_spec ( &( "lucas_theorem" ) ) Specs.lucas_theorem.default.
End lucas_theorem.
Module binomial_digit_mod_prime.
Definition default : Assertion :=
  func_ptr_spec ( &( "binomial_digit_mod_prime" ) ) Specs.binomial_digit_mod_prime.default.
End binomial_digit_mod_prime.
Module modular_power.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End modular_power.
End FnPtrSpec.

(*----- Function binomial_digit_mod_prime -----*)

Definition binomial_digit_mod_prime_safety_wit_1 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > upper)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)),
  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ False ”
.

Definition binomial_digit_mod_prime_safety_wit_2 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= upper)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)),
  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ ((upper - lower ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (upper - lower )) ”
.

Definition binomial_digit_mod_prime_safety_wit_3 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ ((upper - lower ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (upper - lower )) ”
.

Definition binomial_digit_mod_prime_safety_wit_4 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "numerator" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> (upper - lower ))
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_5 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "numerator" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_6 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "denominator" ) )) # Int  |->_)
  **  ((( &( "numerator" ) )) # Int  |-> 1)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> (upper - lower ))
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_7 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "denominator" ) )) # Int  |->_)
  **  ((( &( "numerator" ) )) # Int  |-> 1)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_8 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "denominator" ) )) # Int  |-> 1)
  **  ((( &( "numerator" ) )) # Int  |-> 1)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> (upper - lower ))
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_9 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "denominator" ) )) # Int  |-> 1)
  **  ((( &( "numerator" ) )) # Int  |-> 1)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_10 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ (((upper - lower_2 ) + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((upper - lower_2 ) + i )) ”
.

Definition binomial_digit_mod_prime_safety_wit_11 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ ((upper - lower_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (upper - lower_2 )) ”
.

Definition binomial_digit_mod_prime_safety_wit_12 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "numerator_product" ) )) # Int64  |->_)
  **  ((( &( "factor" ) )) # Int  |-> ((upper - lower_2 ) + i ))
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ ((numerator * ((upper - lower_2 ) + i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (numerator * ((upper - lower_2 ) + i ) )) ”
.

Definition binomial_digit_mod_prime_safety_wit_13 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "denominator_product" ) )) # Int64  |->_)
  **  ((( &( "numerator_product" ) )) # Int64  |-> (numerator * ((upper - lower_2 ) + i ) ))
  **  ((( &( "factor" ) )) # Int  |-> ((upper - lower_2 ) + i ))
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ ((denominator * i ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (denominator * i )) ”
.

Definition binomial_digit_mod_prime_safety_wit_14 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "denominator_product" ) )) # Int64  |-> (denominator * i ))
  **  ((( &( "numerator_product" ) )) # Int64  |-> (numerator * ((upper - lower_2 ) + i ) ))
  **  ((( &( "factor" ) )) # Int  |-> ((upper - lower_2 ) + i ))
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ (((numerator * ((upper - lower_2 ) + i ) ) <> (INT64_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition binomial_digit_mod_prime_safety_wit_15 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "denominator_product" ) )) # Int64  |-> (denominator * i ))
  **  ((( &( "numerator_product" ) )) # Int64  |-> (numerator * ((upper - lower_2 ) + i ) ))
  **  ((( &( "factor" ) )) # Int  |-> ((upper - lower_2 ) + i ))
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)))
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ (((denominator * i ) <> (INT64_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition binomial_digit_mod_prime_safety_wit_16 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)))
  **  ((( &( "denominator" ) )) # Int  |-> (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition binomial_digit_mod_prime_safety_wit_17 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numerator" ) )) # Int  |-> (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)))
  **  ((( &( "denominator" ) )) # Int  |-> (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition binomial_digit_mod_prime_safety_wit_18 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "inverse" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ ((prime - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (prime - 2 )) ”
.

Definition binomial_digit_mod_prime_safety_wit_19 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "inverse" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition binomial_digit_mod_prime_safety_wit_20 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z) (retval: Z)  (PreH1 : (ModularPower denominator (prime - 2 ) prime retval )) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH10 : (0 <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2 ))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1 ))) (PreH14 : (0 <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : (0 <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "inverse" ) )) # Int  |-> retval)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ ((numerator * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (numerator * retval )) ”
.

Definition binomial_digit_mod_prime_safety_wit_21 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z) (retval: Z)  (PreH1 : (ModularPower denominator (prime - 2 ) prime retval )) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH10 : (0 <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2 ))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1 ))) (PreH14 : (0 <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : (0 <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((( &( "answer" ) )) # Int64  |-> (numerator * retval ))
  **  ((( &( "inverse" ) )) # Int  |-> retval)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower_2)
  **  ((( &( "numerator" ) )) # Int  |-> numerator)
  **  ((( &( "denominator" ) )) # Int  |-> denominator)
|--
  “ (((numerator * retval ) <> (INT64_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition binomial_digit_mod_prime_entail_wit_1_1 :=
(
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  TT && emp 
|--
  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (upper < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ ((upper - lower ) = (Z.min (lower) ((upper - lower )))) ”
  &&  “ (0 <= (upper - lower )) ”
  &&  “ ((upper - lower ) <= (upper - (upper - lower ) )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((upper - lower ) + 1 )) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < prime) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < prime) ”
  &&  “ (DigitProductProgress upper (upper - lower ) prime 1 1 1 ) ”
  &&  emp
) \/
(
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  TT && emp 
|--
  “ (DigitProductProgress upper (upper - lower ) prime 1 1 1 ) ”
  &&  “ ((upper - lower ) = (Z.min (lower) ((upper - lower )))) ”
  &&  emp
).

Definition binomial_digit_mod_prime_entail_wit_1_1_split_goal_1 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  (DigitProductProgress upper (upper - lower ) prime 1 1 1 )
.

Definition binomial_digit_mod_prime_entail_wit_1_1_split_goal_2 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower > (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  ((upper - lower ) = (Z.min (lower) ((upper - lower ))))
.

Definition binomial_digit_mod_prime_entail_wit_1_2 :=
(
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  TT && emp 
|--
  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (upper < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (lower = (Z.min (lower) ((upper - lower )))) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= (upper - lower )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (lower + 1 )) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < prime) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < prime) ”
  &&  “ (DigitProductProgress upper lower prime 1 1 1 ) ”
  &&  emp
) \/
(
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  TT && emp 
|--
  “ (DigitProductProgress upper lower prime 1 1 1 ) ”
  &&  “ (lower = (Z.min (lower) ((upper - lower )))) ”
  &&  emp
).

Definition binomial_digit_mod_prime_entail_wit_1_2_split_goal_1 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  (DigitProductProgress upper lower prime 1 1 1 )
.

Definition binomial_digit_mod_prime_entail_wit_1_2_split_goal_2 :=
forall (upper: Z) (lower: Z) (prime: Z)  (PreH1 : (lower <= (upper - lower ))) (PreH2 : (lower <= upper)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)),
  (lower = (Z.min (lower) ((upper - lower ))))
.

Definition binomial_digit_mod_prime_entail_wit_2 :=
(
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  TT && emp 
|--
  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (upper < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (lower_2 = (Z.min (lower) ((upper - lower )))) ”
  &&  “ (0 <= lower_2) ”
  &&  “ (lower_2 <= (upper - lower_2 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (lower_2 + 1 )) ”
  &&  “ (0 <= (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32))) ”
  &&  “ ((signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) < prime) ”
  &&  “ (0 <= (signed_last_nbits (((denominator * i ) % ( prime ) )) (32))) ”
  &&  “ ((signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) < prime) ”
  &&  “ (DigitProductProgress upper lower_2 prime (i + 1 ) (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) ) ”
  &&  emp
) \/
(
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  TT && emp 
|--
  “ (DigitProductProgress upper lower_2 prime (i + 1 ) (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) ) ”
  &&  “ ((signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) < prime) ”
  &&  “ (0 <= (signed_last_nbits (((denominator * i ) % ( prime ) )) (32))) ”
  &&  “ ((signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) < prime) ”
  &&  “ (0 <= (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32))) ”
  &&  emp
).

Definition binomial_digit_mod_prime_entail_wit_2_split_goal_1 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  (DigitProductProgress upper lower_2 prime (i + 1 ) (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) )
.

Definition binomial_digit_mod_prime_entail_wit_2_split_goal_2 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((signed_last_nbits (((denominator * i ) % ( prime ) )) (32)) < prime)
.

Definition binomial_digit_mod_prime_entail_wit_2_split_goal_3 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  (0 <= (signed_last_nbits (((denominator * i ) % ( prime ) )) (32)))
.

Definition binomial_digit_mod_prime_entail_wit_2_split_goal_4 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  ((signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)) < prime)
.

Definition binomial_digit_mod_prime_entail_wit_2_split_goal_5 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i <= lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  (0 <= (signed_last_nbits (((numerator * ((upper - lower_2 ) + i ) ) % ( prime ) )) (32)))
.

Definition binomial_digit_mod_prime_return_wit_1 :=
(
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z) (retval: Z)  (PreH1 : (ModularPower denominator (prime - 2 ) prime retval )) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH10 : (0 <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2 ))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1 ))) (PreH14 : (0 <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : (0 <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  TT && emp 
|--
  “ (BinomialDigitResidue upper lower prime (signed_last_nbits (((numerator * retval ) % ( prime ) )) (32)) ) ”
  &&  emp
) \/
(
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z) (retval: Z)  (PreH1 : (ModularPower denominator (prime - 2 ) prime retval )) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH10 : (0 <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2 ))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1 ))) (PreH14 : (0 <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : (0 <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  TT && emp 
|--
  “ (BinomialDigitResidue upper lower prime (signed_last_nbits (((numerator * retval ) % ( prime ) )) (32)) ) ”
  &&  emp
).

Definition binomial_digit_mod_prime_return_wit_1_split_goal_1 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z) (retval: Z)  (PreH1 : (ModularPower denominator (prime - 2 ) prime retval )) (PreH2 : (i > lower_2)) (PreH3 : (PrimeForLucas prime )) (PreH4 : (0 <= lower)) (PreH5 : (lower <= upper)) (PreH6 : (upper < prime)) (PreH7 : (2 <= prime)) (PreH8 : (prime <= 100000)) (PreH9 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH10 : (0 <= lower_2)) (PreH11 : (lower_2 <= (upper - lower_2 ))) (PreH12 : (1 <= i)) (PreH13 : (i <= (lower_2 + 1 ))) (PreH14 : (0 <= numerator)) (PreH15 : (numerator < prime)) (PreH16 : (0 <= denominator)) (PreH17 : (denominator < prime)) (PreH18 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  (BinomialDigitResidue upper lower prime (signed_last_nbits (((numerator * retval ) % ( prime ) )) (32)) )
.

Definition binomial_digit_mod_prime_partial_solve_wit_1 :=
forall (upper: Z) (lower: Z) (prime: Z) (lower_2: Z) (i: Z) (numerator: Z) (denominator: Z)  (PreH1 : (i > lower_2)) (PreH2 : (PrimeForLucas prime )) (PreH3 : (0 <= lower)) (PreH4 : (lower <= upper)) (PreH5 : (upper < prime)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (lower_2 = (Z.min (lower) ((upper - lower ))))) (PreH9 : (0 <= lower_2)) (PreH10 : (lower_2 <= (upper - lower_2 ))) (PreH11 : (1 <= i)) (PreH12 : (i <= (lower_2 + 1 ))) (PreH13 : (0 <= numerator)) (PreH14 : (numerator < prime)) (PreH15 : (0 <= denominator)) (PreH16 : (denominator < prime)) (PreH17 : (DigitProductProgress upper lower_2 prime i numerator denominator )),
  TT && emp 
|--
  “ (0 <= denominator) ”
  &&  “ (denominator < prime) ”
  &&  “ (0 <= (prime - 2 )) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (i > lower_2) ”
  &&  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (upper < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (lower_2 = (Z.min (lower) ((upper - lower )))) ”
  &&  “ (0 <= lower_2) ”
  &&  “ (lower_2 <= (upper - lower_2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= (lower_2 + 1 )) ”
  &&  “ (0 <= numerator) ”
  &&  “ (numerator < prime) ”
  &&  “ (0 <= denominator) ”
  &&  “ (denominator < prime) ”
  &&  “ (DigitProductProgress upper lower_2 prime i numerator denominator ) ”
  &&  emp
.

(*----- Function lucas_theorem -----*)

Definition lucas_theorem_safety_wit_1 :=
forall (n: Z) (m: Z) (prime: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )),
  ((( &( "upper" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ ((n + m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + m )) ”
.

Definition lucas_theorem_safety_wit_2 :=
forall (n: Z) (m: Z) (prime: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "lower" ) )) # Int  |-> n)
  **  ((( &( "upper" ) )) # Int  |-> (n + m ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucas_theorem_safety_wit_3 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (0 <= n)) (PreH2 : (0 <= m)) (PreH3 : (2 <= prime)) (PreH4 : (prime <= 100000)) (PreH5 : (PrimeForLucas prime )) (PreH6 : (0 <= lower)) (PreH7 : (lower <= upper)) (PreH8 : (0 <= result)) (PreH9 : (result < prime)) (PreH10 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucas_theorem_safety_wit_4 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (upper <= 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime )) (PreH7 : (0 <= lower)) (PreH8 : (lower <= upper)) (PreH9 : (0 <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucas_theorem_safety_wit_5 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (lower > 0)) (PreH2 : (upper <= 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ False ”
.

Definition lucas_theorem_safety_wit_6 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime )) (PreH7 : (0 <= lower)) (PreH8 : (lower <= upper)) (PreH9 : (0 <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "upper_digit" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((upper <> (INT_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition lucas_theorem_safety_wit_7 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= n)) (PreH3 : (0 <= m)) (PreH4 : (2 <= prime)) (PreH5 : (prime <= 100000)) (PreH6 : (PrimeForLucas prime )) (PreH7 : (0 <= lower)) (PreH8 : (lower <= upper)) (PreH9 : (0 <= result)) (PreH10 : (result < prime)) (PreH11 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "lower_digit" ) )) # Int  |->_)
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((lower <> (INT_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition lucas_theorem_safety_wit_8 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) > (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucas_theorem_safety_wit_9 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "product" ) )) # Int64  |->_)
  **  ((( &( "digit_binomial" ) )) # Int  |-> retval)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((result * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (result * retval )) ”
.

Definition lucas_theorem_safety_wit_10 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "product" ) )) # Int64  |-> (result * retval ))
  **  ((( &( "digit_binomial" ) )) # Int  |-> retval)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((result * retval ) <> (INT64_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition lucas_theorem_safety_wit_11 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "product" ) )) # Int64  |-> (result * retval ))
  **  ((( &( "digit_binomial" ) )) # Int  |-> retval)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * retval ) % ( prime ) )) (32)))
|--
  “ ((upper <> (INT_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition lucas_theorem_safety_wit_12 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "product" ) )) # Int64  |-> (result * retval ))
  **  ((( &( "digit_binomial" ) )) # Int  |-> retval)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> (upper ÷ prime ))
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * retval ) % ( prime ) )) (32)))
|--
  “ ((lower <> (INT_MIN)) \/ (prime <> (-1))) ”
  &&  “ (prime <> 0) ”
.

Definition lucas_theorem_entail_wit_1 :=
(
forall (n: Z) (m: Z) (prime: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )),
  TT && emp 
|--
  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= (n + m )) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < prime) ”
  &&  “ (LucasProgress (n + m ) n prime (n + m ) n 1 ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (prime: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )),
  TT && emp 
|--
  “ (LucasProgress (n + m ) n prime (n + m ) n 1 ) ”
  &&  emp
).

Definition lucas_theorem_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (prime: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )),
  (LucasProgress (n + m ) n prime (n + m ) n 1 )
.

Definition lucas_theorem_entail_wit_2 :=
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= (lower ÷ prime )) ”
  &&  “ ((lower ÷ prime ) <= (upper ÷ prime )) ”
  &&  “ (0 <= (signed_last_nbits (((result * retval ) % ( prime ) )) (32))) ”
  &&  “ ((signed_last_nbits (((result * retval ) % ( prime ) )) (32)) < prime) ”
  &&  “ (LucasProgress (n + m ) n prime (upper ÷ prime ) (lower ÷ prime ) (signed_last_nbits (((result * retval ) % ( prime ) )) (32)) ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (LucasProgress (n + m ) n prime (upper ÷ prime ) (lower ÷ prime ) (signed_last_nbits (((result * retval ) % ( prime ) )) (32)) ) ”
  &&  “ ((signed_last_nbits (((result * retval ) % ( prime ) )) (32)) < prime) ”
  &&  “ (0 <= (signed_last_nbits (((result * retval ) % ( prime ) )) (32))) ”
  &&  “ ((lower ÷ prime ) <= (upper ÷ prime )) ”
  &&  “ (0 <= (lower ÷ prime )) ”
  &&  emp
).

Definition lucas_theorem_entail_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  (LucasProgress (n + m ) n prime (upper ÷ prime ) (lower ÷ prime ) (signed_last_nbits (((result * retval ) % ( prime ) )) (32)) )
.

Definition lucas_theorem_entail_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((signed_last_nbits (((result * retval ) % ( prime ) )) (32)) < prime)
.

Definition lucas_theorem_entail_wit_2_split_goal_3 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  (0 <= (signed_last_nbits (((result * retval ) % ( prime ) )) (32)))
.

Definition lucas_theorem_entail_wit_2_split_goal_4 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  ((lower ÷ prime ) <= (upper ÷ prime ))
.

Definition lucas_theorem_entail_wit_2_split_goal_5 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z) (retval: Z)  (PreH1 : (BinomialDigitResidue (upper % ( prime ) ) (lower % ( prime ) ) prime retval )) (PreH2 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH3 : (upper > 0)) (PreH4 : (0 <= n)) (PreH5 : (0 <= m)) (PreH6 : (2 <= prime)) (PreH7 : (prime <= 100000)) (PreH8 : (PrimeForLucas prime )) (PreH9 : (0 <= lower)) (PreH10 : (lower <= upper)) (PreH11 : (0 <= result)) (PreH12 : (result < prime)) (PreH13 : (LucasProgress (n + m ) n prime upper lower result )),
  (0 <= (lower ÷ prime ))
.

Definition lucas_theorem_return_wit_1 :=
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (lower <= 0)) (PreH2 : (upper <= 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime result ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (lower <= 0)) (PreH2 : (upper <= 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime result ) ”
  &&  emp
).

Definition lucas_theorem_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (lower <= 0)) (PreH2 : (upper <= 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  (LucasBinomialResidue n m prime result )
.

Definition lucas_theorem_return_wit_2 :=
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) > (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime 0 ) ”
  &&  emp
) \/
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) > (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (LucasBinomialResidue n m prime 0 ) ”
  &&  emp
).

Definition lucas_theorem_return_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) > (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  (LucasBinomialResidue n m prime 0 )
.

Definition lucas_theorem_partial_solve_wit_1_pure :=
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "digit_binomial" ) )) # Int  |->_)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((upper % ( prime ) ) < prime) ”
  &&  “ (0 <= (lower % ( prime ) )) ”
) \/
(
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((upper % ( prime ) ) <= INT_MAX)) (PreH8 : ((lower % ( prime ) ) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((upper % ( prime ) ) >= INT_MIN)) (PreH16 : ((lower % ( prime ) ) >= INT_MIN)) (PreH17 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH18 : (upper > 0)) (PreH19 : (0 <= n)) (PreH20 : (0 <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime )) (PreH24 : (0 <= lower)) (PreH25 : (lower <= upper)) (PreH26 : (0 <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "digit_binomial" ) )) # Int  |->_)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= (lower % ( prime ) )) ”
  &&  “ ((upper % ( prime ) ) < prime) ”
).

Definition lucas_theorem_partial_solve_wit_1_pure_split_goal_1 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((upper % ( prime ) ) <= INT_MAX)) (PreH8 : ((lower % ( prime ) ) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((upper % ( prime ) ) >= INT_MIN)) (PreH16 : ((lower % ( prime ) ) >= INT_MIN)) (PreH17 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH18 : (upper > 0)) (PreH19 : (0 <= n)) (PreH20 : (0 <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime )) (PreH24 : (0 <= lower)) (PreH25 : (lower <= upper)) (PreH26 : (0 <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "digit_binomial" ) )) # Int  |->_)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= (lower % ( prime ) )) ”
.

Definition lucas_theorem_partial_solve_wit_1_pure_split_goal_2 :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : (result <= INT_MAX)) (PreH2 : (upper <= INT_MAX)) (PreH3 : (lower <= INT_MAX)) (PreH4 : (prime <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((upper % ( prime ) ) <= INT_MAX)) (PreH8 : ((lower % ( prime ) ) <= INT_MAX)) (PreH9 : (result >= INT_MIN)) (PreH10 : (upper >= INT_MIN)) (PreH11 : (lower >= INT_MIN)) (PreH12 : (prime >= INT_MIN)) (PreH13 : (m >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((upper % ( prime ) ) >= INT_MIN)) (PreH16 : ((lower % ( prime ) ) >= INT_MIN)) (PreH17 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH18 : (upper > 0)) (PreH19 : (0 <= n)) (PreH20 : (0 <= m)) (PreH21 : (2 <= prime)) (PreH22 : (prime <= 100000)) (PreH23 : (PrimeForLucas prime )) (PreH24 : (0 <= lower)) (PreH25 : (lower <= upper)) (PreH26 : (0 <= result)) (PreH27 : (result < prime)) (PreH28 : (LucasProgress (n + m ) n prime upper lower result )),
  ((( &( "digit_binomial" ) )) # Int  |->_)
  **  ((( &( "lower_digit" ) )) # Int  |-> (lower % ( prime ) ))
  **  ((( &( "upper_digit" ) )) # Int  |-> (upper % ( prime ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "prime" ) )) # Int  |-> prime)
  **  ((( &( "lower" ) )) # Int  |-> lower)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((upper % ( prime ) ) < prime) ”
.

Definition lucas_theorem_partial_solve_wit_1_aux :=
forall (n: Z) (m: Z) (prime: Z) (lower: Z) (upper: Z) (result: Z)  (PreH1 : ((lower % ( prime ) ) <= (upper % ( prime ) ))) (PreH2 : (upper > 0)) (PreH3 : (0 <= n)) (PreH4 : (0 <= m)) (PreH5 : (2 <= prime)) (PreH6 : (prime <= 100000)) (PreH7 : (PrimeForLucas prime )) (PreH8 : (0 <= lower)) (PreH9 : (lower <= upper)) (PreH10 : (0 <= result)) (PreH11 : (result < prime)) (PreH12 : (LucasProgress (n + m ) n prime upper lower result )),
  TT && emp 
|--
  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= (lower % ( prime ) )) ”
  &&  “ ((lower % ( prime ) ) <= (upper % ( prime ) )) ”
  &&  “ ((upper % ( prime ) ) < prime) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ ((lower % ( prime ) ) <= (upper % ( prime ) )) ”
  &&  “ (upper > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= m) ”
  &&  “ (2 <= prime) ”
  &&  “ (prime <= 100000) ”
  &&  “ (PrimeForLucas prime ) ”
  &&  “ (0 <= lower) ”
  &&  “ (lower <= upper) ”
  &&  “ (0 <= result) ”
  &&  “ (result < prime) ”
  &&  “ (LucasProgress (n + m ) n prime upper lower result ) ”
  &&  emp
.

Definition lucas_theorem_partial_solve_wit_1 := lucas_theorem_partial_solve_wit_1_pure -> lucas_theorem_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_binomial_digit_mod_prime_safety_wit_1 : binomial_digit_mod_prime_safety_wit_1.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_2 : binomial_digit_mod_prime_safety_wit_2.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_3 : binomial_digit_mod_prime_safety_wit_3.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_4 : binomial_digit_mod_prime_safety_wit_4.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_5 : binomial_digit_mod_prime_safety_wit_5.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_6 : binomial_digit_mod_prime_safety_wit_6.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_7 : binomial_digit_mod_prime_safety_wit_7.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_8 : binomial_digit_mod_prime_safety_wit_8.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_9 : binomial_digit_mod_prime_safety_wit_9.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_10 : binomial_digit_mod_prime_safety_wit_10.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_11 : binomial_digit_mod_prime_safety_wit_11.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_12 : binomial_digit_mod_prime_safety_wit_12.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_13 : binomial_digit_mod_prime_safety_wit_13.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_14 : binomial_digit_mod_prime_safety_wit_14.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_15 : binomial_digit_mod_prime_safety_wit_15.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_16 : binomial_digit_mod_prime_safety_wit_16.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_17 : binomial_digit_mod_prime_safety_wit_17.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_18 : binomial_digit_mod_prime_safety_wit_18.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_19 : binomial_digit_mod_prime_safety_wit_19.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_20 : binomial_digit_mod_prime_safety_wit_20.
Axiom proof_of_binomial_digit_mod_prime_safety_wit_21 : binomial_digit_mod_prime_safety_wit_21.
Axiom proof_of_binomial_digit_mod_prime_entail_wit_1_1 : binomial_digit_mod_prime_entail_wit_1_1.
Axiom proof_of_binomial_digit_mod_prime_entail_wit_1_2 : binomial_digit_mod_prime_entail_wit_1_2.
Axiom proof_of_binomial_digit_mod_prime_entail_wit_2 : binomial_digit_mod_prime_entail_wit_2.
Axiom proof_of_binomial_digit_mod_prime_return_wit_1 : binomial_digit_mod_prime_return_wit_1.
Axiom proof_of_binomial_digit_mod_prime_partial_solve_wit_1 : binomial_digit_mod_prime_partial_solve_wit_1.
Axiom proof_of_lucas_theorem_safety_wit_1 : lucas_theorem_safety_wit_1.
Axiom proof_of_lucas_theorem_safety_wit_2 : lucas_theorem_safety_wit_2.
Axiom proof_of_lucas_theorem_safety_wit_3 : lucas_theorem_safety_wit_3.
Axiom proof_of_lucas_theorem_safety_wit_4 : lucas_theorem_safety_wit_4.
Axiom proof_of_lucas_theorem_safety_wit_5 : lucas_theorem_safety_wit_5.
Axiom proof_of_lucas_theorem_safety_wit_6 : lucas_theorem_safety_wit_6.
Axiom proof_of_lucas_theorem_safety_wit_7 : lucas_theorem_safety_wit_7.
Axiom proof_of_lucas_theorem_safety_wit_8 : lucas_theorem_safety_wit_8.
Axiom proof_of_lucas_theorem_safety_wit_9 : lucas_theorem_safety_wit_9.
Axiom proof_of_lucas_theorem_safety_wit_10 : lucas_theorem_safety_wit_10.
Axiom proof_of_lucas_theorem_safety_wit_11 : lucas_theorem_safety_wit_11.
Axiom proof_of_lucas_theorem_safety_wit_12 : lucas_theorem_safety_wit_12.
Axiom proof_of_lucas_theorem_entail_wit_1 : lucas_theorem_entail_wit_1.
Axiom proof_of_lucas_theorem_entail_wit_2 : lucas_theorem_entail_wit_2.
Axiom proof_of_lucas_theorem_return_wit_1 : lucas_theorem_return_wit_1.
Axiom proof_of_lucas_theorem_return_wit_2 : lucas_theorem_return_wit_2.
Axiom proof_of_lucas_theorem_partial_solve_wit_1_pure : lucas_theorem_partial_solve_wit_1_pure.
Axiom proof_of_lucas_theorem_partial_solve_wit_1 : lucas_theorem_partial_solve_wit_1.

End VC_Correct.
