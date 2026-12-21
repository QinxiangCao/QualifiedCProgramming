From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export branch_destruct_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := branch_destruct_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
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
(orp
  (“ (x = y) ”
  &&  “ (retval = 1) ”
  &&  emp)
  (“ (x <> y) ”
  &&  “ (retval = 0) ”
  &&  emp)))
  F.
End WithCEnv.
End example.
End Specs.

Module FnPtrSpec.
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
