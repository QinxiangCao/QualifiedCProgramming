From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes Require Export sieve_of_eratosthenes_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_lib.
Module Export ProgramPredicates := sieve_of_eratosthenes_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
ALL (initial: (@list Z)),
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as f)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (((@Zlength Z) (initial)) = n) ”
  &&  (IntArray.seg f 1 (n + 1 ) initial )))
  (fun '((_ as n), (_ as f)) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (PrimeIndicatorList n result ) ”
  &&  (IntArray.seg f 1 (n + 1 ) result )))
  F.
End WithCEnv.
End solve.
End Specs.

Module FnPtrSpec.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End WithCEnv.
End solve.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
