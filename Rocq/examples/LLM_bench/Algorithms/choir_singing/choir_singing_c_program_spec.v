From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.choir_singing Require Export choir_singing_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib.
Module Export ProgramPredicates := choir_singing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module choir_singing.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (heights: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (2 <= numsSize) ”
  &&  “ (numsSize <= 100) ”
  &&  “ (((@Zlength Z) (heights)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le (130)) heights ) ”
  &&  “ ((@Forall Z) (Z.ge (230)) heights ) ”
  &&  (IntArray.full nums numsSize heights )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (ChoirMinimumRemovals heights retval ) ”
  &&  (IntArray.full nums numsSize heights )))
  F.
End WithCEnv.
End choir_singing.
End Specs.

Module FnPtrSpec.
Module choir_singing.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "choir_singing" ) ) Specs.choir_singing.default.
End WithCEnv.
End choir_singing.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
