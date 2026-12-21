From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler Require Export sieve_of_euler_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sieve_of_euler.sieve_of_euler_lib.
Module Export ProgramPredicates := sieve_of_euler_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module get_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (prime0: (@list Z)),
HoareFun ([i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as n), ((_ as tot), (_ as prime))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 46340) ”
  &&  “ (((@Zlength Z) (prime0)) = n) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime0 )))
  (fun '((_ as n), ((_ as tot), (_ as prime))) retval =>
  (EX (prime_out: (@list Z))  (final_tot: Z) ,
  “ (retval = prime) ”
  &&  “ (0 <= final_tot) ”
  &&  “ (final_tot <= n) ”
  &&  “ (Modern.PrimePrefixList n final_tot prime_out ) ”
  &&  (IntArray.seg prime 1 (n + 1 ) prime_out )))
  F.
End WithCEnv.
End get_prime.
End Specs.

Module FnPtrSpec.
Module get_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_prime" ) ) Specs.get_prime.default.
End WithCEnv.
End get_prime.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
