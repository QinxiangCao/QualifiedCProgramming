From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export max3_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := max3_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module max3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  “ (INT_MIN <= y) ”
  &&  “ (y <= INT_MAX) ”
  &&  “ (INT_MIN <= z) ”
  &&  “ (z <= INT_MAX) ”
  &&  emp))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (“ (retval >= x) ”
  &&  “ (retval >= y) ”
  &&  “ (retval >= z) ”
  &&  emp))
  F.
End WithCEnv.
End max3.
End Specs.

Module FnPtrSpec.
Module max3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "max3" ) ) Specs.max3.default.
End WithCEnv.
End max3.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
