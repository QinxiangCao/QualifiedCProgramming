From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence Require Export longest_common_sequence_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.longest_common_sequence.longest_common_sequence_lib.
Module Export ProgramPredicates := longest_common_sequence_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module longest_common_sequence.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (ys: (@list Z)),
HoareFun ([ * i32;  * i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  “ (((@Zlength Z) (ys)) = n) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )))
  (fun '((_ as x), ((_ as y), (_ as n))) retval =>
  (“ (LCSNLength xs ys retval ) ”
  &&  (IntArray.full x n xs )
  **  (IntArray.full y n ys )))
  F.
End WithCEnv.
End longest_common_sequence.
End Specs.

Module FnPtrSpec.
Module longest_common_sequence.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "longest_common_sequence" ) ) Specs.longest_common_sequence.default.
End WithCEnv.
End longest_common_sequence.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
