From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence Require Export longest_increasing_subsequence_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib.
Module Export ProgramPredicates := longest_increasing_subsequence_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lengthOfLIS.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (1 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (LISLength l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End WithCEnv.
End lengthOfLIS.
End Specs.

Module FnPtrSpec.
Module lengthOfLIS.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lengthOfLIS" ) ) Specs.lengthOfLIS.default.
End WithCEnv.
End lengthOfLIS.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
