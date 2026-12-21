From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_linear Require Export container_with_most_water_linear_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_linear.container_with_most_water_linear_lib.
Module Export ProgramPredicates := container_with_most_water_linear_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maxAreaLinear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as height), (_ as heightSize)) =>
  (“ (2 <= heightSize) ”
  &&  “ (heightSize <= 100000) ”
  &&  “ (height <> 0) ”
  &&  “ (((@Zlength Z) (l)) = heightSize) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full height heightSize l )))
  (fun '((_ as height), (_ as heightSize)) retval =>
  (“ (MaximumContainerArea l retval ) ”
  &&  (IntArray.full height heightSize l )))
  F.
End WithCEnv.
End maxAreaLinear.
End Specs.

Module FnPtrSpec.
Module maxAreaLinear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxAreaLinear" ) ) Specs.maxAreaLinear.default.
End WithCEnv.
End maxAreaLinear.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
