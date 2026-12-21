From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export Always_pos_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.Apos_lib.
Module Export ProgramPredicates := Always_pos_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module Always_positive.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Always_pos (a) (b) (c))) ”
  &&  emp))
  F.
End WithCEnv.
End Always_positive.
Module Always_positive_simple.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Always_pos (a) (b) (c))) ”
  &&  emp))
  F.
End WithCEnv.
End Always_positive_simple.
End Specs.

Module FnPtrSpec.
Module Always_positive.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "Always_positive" ) ) Specs.Always_positive.default.
End WithCEnv.
End Always_positive.
Module Always_positive_simple.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "Always_positive_simple" ) ) Specs.Always_positive_simple.default.
End WithCEnv.
End Always_positive_simple.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
