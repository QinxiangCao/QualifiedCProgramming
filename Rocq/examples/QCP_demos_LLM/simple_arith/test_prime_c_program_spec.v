From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Export test_prime_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib.
Module Export ProgramPredicates := test_prime_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module test_prime_sqrt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32], i32)%ctype :=
  fun F =>
HoareFun ([u32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (prime x ) ”
  &&  emp)))
  F.
End WithCEnv.
End test_prime_sqrt.
Module test_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32], i32)%ctype :=
  fun F =>
HoareFun ([u32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (prime x ) ”
  &&  emp)))
  F.
End WithCEnv.
End test_prime.
End Specs.

Module FnPtrSpec.
Module test_prime_sqrt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_prime_sqrt" ) ) Specs.test_prime_sqrt.default.
End WithCEnv.
End test_prime_sqrt.
Module test_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_prime" ) ) Specs.test_prime.default.
End WithCEnv.
End test_prime.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
