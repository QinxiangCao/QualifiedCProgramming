From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export chars_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := chars_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module chars_initialize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i8], void)%ctype :=
  fun F =>
HoareFun ([ * i8; i32; i8], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as m))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.undef_full a n )))
  (fun '((_ as a), ((_ as n), (_ as m))) (_ : unit) =>
  ((CharArray.full a n ((@repeat_Z Z) (m) (n)) )))
  F.
End WithCEnv.
End chars_initialize.
End Specs.

Module FnPtrSpec.
Module chars_initialize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "chars_initialize" ) ) Specs.chars_initialize.default.
End WithCEnv.
End chars_initialize.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
