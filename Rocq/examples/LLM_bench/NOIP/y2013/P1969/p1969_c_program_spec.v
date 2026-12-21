From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Export p1969_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1969.p1969_lib.
Module Export ProgramPredicates := p1969_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimum_build_operations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([i32;  * i32], i32)%ctype
  (fun '((_ as width), (_ as heights)) =>
  (“ (p1969_input width values ) ”
  &&  (IntArray.full heights width values )))
  (fun '((_ as width), (_ as heights)) retval =>
  (“ (p1969_spec values retval ) ”
  &&  “ (retval = (p1969_prefix_cost (values) (width))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  (IntArray.full heights width values )))
  F.
End WithCEnv.
End minimum_build_operations.
End Specs.

Module FnPtrSpec.
Module minimum_build_operations.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum_build_operations" ) ) Specs.minimum_build_operations.default.
End WithCEnv.
End minimum_build_operations.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
