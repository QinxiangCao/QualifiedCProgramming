From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export multiinv_examples_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := multiinv_examples_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module unmatched.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
(orp
  (“ (x = 0) ”
  &&  emp)
  (“ (x = 1) ”
  &&  emp)))
  (fun x retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (x = 0) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ (x = 1) ”
  &&  emp)))
  F.
End WithCEnv.
End unmatched.
Module example.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (x < 50) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = 1) ”
  &&  emp))
  F.
End WithCEnv.
End example.
End Specs.

Module FnPtrSpec.
Module unmatched.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "unmatched" ) ) Specs.unmatched.default.
End WithCEnv.
End unmatched.
Module example.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "example" ) ) Specs.example.default.
End WithCEnv.
End example.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
