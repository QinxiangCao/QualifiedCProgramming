From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Export prime_factorization_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1075.prime_factorization_lib.
Module Export ProgramPredicates := prime_factorization_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module largest_prime_factor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun n =>
  (EX (p: Z)  (q: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 2000000000) ”
  &&  “ (prime p ) ”
  &&  “ (prime q ) ”
  &&  “ (p < q) ”
  &&  “ (n = (p * q )) ”
  &&  emp))
  (fun n retval =>
  (“ (LargerPrimeFactor n retval ) ”
  &&  emp))
  F.
End WithCEnv.
End largest_prime_factor.
End Specs.

Module FnPtrSpec.
Module largest_prime_factor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "largest_prime_factor" ) ) Specs.largest_prime_factor.default.
End WithCEnv.
End largest_prime_factor.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
