From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1091 Require Export P1091_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1091.P1091_lib.
Module Export ProgramPredicates := P1091_c_program.RecordPredicates(naive_C_Rules).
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
ALL (values: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as heights), (_ as n)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@Forall Z) (Z.le (130)) values ) ”
  &&  “ ((@Forall Z) (Z.ge (230)) values ) ”
  &&  (IntArray.full heights n values )))
  (fun '((_ as heights), (_ as n)) retval =>
  (“ (ChoirMinimumRemovals values retval ) ”
  &&  (IntArray.full heights n values )))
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
