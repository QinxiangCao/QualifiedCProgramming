From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.insertion_sort Require Export insertion_sort_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_lib.
Module Export ProgramPredicates := insertion_sort_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sortArray.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as nums), ((_ as numsSize), (_ as returnSize))) =>
  (“ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ (1 <= numsSize) ”
  &&  “ (numsSize <= 50000) ”
  &&  (IntArray.full nums numsSize l )
  **  ((returnSize) # Int  |->_)))
  (fun '((_ as nums), ((_ as numsSize), (_ as returnSize))) retval =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full retval numsSize l1 )
  **  ((returnSize) # Int  |-> numsSize)))
  F.
End WithCEnv.
End sortArray.
End Specs.

Module FnPtrSpec.
Module sortArray.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sortArray" ) ) Specs.sortArray.default.
End WithCEnv.
End sortArray.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
