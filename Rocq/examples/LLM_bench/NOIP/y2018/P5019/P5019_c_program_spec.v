From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5019 Require Export P5019_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib.
Module Export ProgramPredicates := P5019_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P5019.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as depth), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) input ) ”
  &&  (IntArray.full depth n input )))
  (fun '((_ as depth), (_ as n)) retval =>
  (“ (MinimumRoadDays input retval ) ”
  &&  (IntArray.full depth n input )))
  F.
End WithCEnv.
End P5019.
End Specs.

Module FnPtrSpec.
Module P5019.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P5019" ) ) Specs.P5019.default.
End WithCEnv.
End P5019.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
