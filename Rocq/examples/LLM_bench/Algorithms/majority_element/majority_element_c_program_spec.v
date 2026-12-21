From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.majority_element Require Export majority_element_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_lib.
Module Export ProgramPredicates := majority_element_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module majorityElement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (EX (x: Z) ,
  “ (IsMajorityElement x l ) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (IsMajorityElement retval l ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End WithCEnv.
End majorityElement.
End Specs.

Module FnPtrSpec.
Module majorityElement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "majorityElement" ) ) Specs.majorityElement.default.
End WithCEnv.
End majorityElement.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
