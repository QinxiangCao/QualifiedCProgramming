From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1190 Require Export water_queue_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1190.water_queue_lib.
Module Export ProgramPredicates := water_queue_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module water_queue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (w: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as water), ((_ as n), ((_ as m), (_ as finish)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (m <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= ((@Znth Z) (i) (w) (0))) /\ (((@Znth Z) (i) (w) (0)) <= 100))) ”
  &&  (IntArray.full water n w )
  **  (IntArray.undef_full finish m )))
  (fun '((_ as water), ((_ as n), ((_ as m), (_ as finish)))) retval =>
  (EX (f: (@list Z)) ,
  “ (WaterQueueSpec w m retval ) ”
  &&  (IntArray.full water n w )
  **  (IntArray.full finish m f )))
  F.
End WithCEnv.
End water_queue.
End Specs.

Module FnPtrSpec.
Module water_queue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "water_queue" ) ) Specs.water_queue.default.
End WithCEnv.
End water_queue.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
