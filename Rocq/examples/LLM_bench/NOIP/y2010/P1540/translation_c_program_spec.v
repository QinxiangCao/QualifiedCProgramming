From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1540 Require Export translation_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1540.translation_lib.
Module Export ProgramPredicates := translation_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module machine_translation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (article: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as words), ((_ as n), ((_ as capacity), (_ as history)))) =>
  (“ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= ((@Znth Z) (i) (article) (0))) /\ (((@Znth Z) (i) (article) (0)) <= 1000))) ”
  &&  (IntArray.full words n article )
  **  (IntArray.undef_full history n )))
  (fun '((_ as words), ((_ as n), ((_ as capacity), (_ as history)))) retval =>
  (EX (inserted: (@list Z)) ,
  “ (retval = (FIFOLookups (capacity) (article))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  (IntArray.full words n article )
  **  (IntArray.seg history 0 retval inserted )
  **  (IntArray.undef_seg history retval n )))
  F.
End WithCEnv.
End machine_translation.
End Specs.

Module FnPtrSpec.
Module machine_translation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "machine_translation" ) ) Specs.machine_translation.default.
End WithCEnv.
End machine_translation.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
