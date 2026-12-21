From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM.simple_arith Require Export delta_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := delta_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module delta.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (Z.abs ((x - y )))) ”
  &&  emp))
  F.
End WithCEnv.
End delta.
End Specs.

Module FnPtrSpec.
Module delta.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "delta" ) ) Specs.delta.default.
End WithCEnv.
End delta.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
