From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export div_test_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.simple_arith.PDiv_lib.
Module Export ProgramPredicates := div_test_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module div_test.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < c) ”
  &&  “ (c <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
  (“ (retval = (Pos_Div ((a * b )) (c) (0))) ”
  &&  emp))
  F.
End WithCEnv.
End div_test.
End Specs.

Module FnPtrSpec.
Module div_test.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "div_test" ) ) Specs.div_test.default.
End WithCEnv.
End div_test.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
