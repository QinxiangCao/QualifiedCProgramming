From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence Require Export max_sum_increasing_sequence_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.max_sum_increasing_sequence.max_sum_increasing_sequence_lib.
Module Export ProgramPredicates := max_sum_increasing_sequence_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maxSumIncreasingSequence.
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
  &&  “ ((@Forall Z) (Z.le (1)) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (MSISMaximum l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End WithCEnv.
End maxSumIncreasingSequence.
End Specs.

Module FnPtrSpec.
Module maxSumIncreasingSequence.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxSumIncreasingSequence" ) ) Specs.maxSumIncreasingSequence.default.
End WithCEnv.
End maxSumIncreasingSequence.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
