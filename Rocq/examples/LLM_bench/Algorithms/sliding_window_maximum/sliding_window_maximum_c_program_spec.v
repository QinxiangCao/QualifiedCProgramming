From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum Require Export sliding_window_maximum_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.sliding_window_maximum.sliding_window_maximum_lib.
Module Export ProgramPredicates := sliding_window_maximum_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maxSlidingWindow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as nums), ((_ as n), ((_ as k), (_ as out)))) =>
  (“ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) l ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.undef_full out ((n - k ) + 1 ) )))
  (fun '((_ as nums), ((_ as n), ((_ as k), (_ as out)))) (_ : unit) =>
  (EX (out_l: (@list Z)) ,
  “ (SlidingWindowMaximum l k out_l ) ”
  &&  (IntArray.full nums n l )
  **  (IntArray.full out ((n - k ) + 1 ) out_l )))
  F.
End WithCEnv.
End maxSlidingWindow.
End Specs.

Module FnPtrSpec.
Module maxSlidingWindow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maxSlidingWindow" ) ) Specs.maxSlidingWindow.default.
End WithCEnv.
End maxSlidingWindow.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
