From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence Require Export longest_nondecreasing_subsequence_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib.
Module Export ProgramPredicates := longest_nondecreasing_subsequence_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module lengthOfLNDS.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as nums), (_ as numsSize)) =>
  (“ (0 <= numsSize) ”
  &&  “ (numsSize <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = numsSize) ”
  &&  (IntArray.full nums numsSize l )))
  (fun '((_ as nums), (_ as numsSize)) retval =>
  (“ (LNDSLength l retval ) ”
  &&  (IntArray.full nums numsSize l )))
  F.
End WithCEnv.
End lengthOfLNDS.
End Specs.

Module FnPtrSpec.
Module lengthOfLNDS.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lengthOfLNDS" ) ) Specs.lengthOfLNDS.default.
End WithCEnv.
End lengthOfLNDS.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
