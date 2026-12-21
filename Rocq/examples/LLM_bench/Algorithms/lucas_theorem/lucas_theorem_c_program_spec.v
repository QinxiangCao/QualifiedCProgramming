From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.lucas_theorem Require Export lucas_theorem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib.
Module Export ProgramPredicates := lucas_theorem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lucas_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End lucas_theorem.
Module binomial_digit_mod_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End binomial_digit_mod_prime.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End modular_power.
End Specs.

Module FnPtrSpec.
Module lucas_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lucas_theorem" ) ) Specs.lucas_theorem.default.
End WithCEnv.
End lucas_theorem.
Module binomial_digit_mod_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "binomial_digit_mod_prime" ) ) Specs.binomial_digit_mod_prime.default.
End WithCEnv.
End binomial_digit_mod_prime.
Module modular_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End WithCEnv.
End modular_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
