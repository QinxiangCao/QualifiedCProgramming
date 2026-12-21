From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1179 Require Export digit_statistics_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1179.digit_statistics_lib.
Module Export ProgramPredicates := digit_statistics_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module digit_statistics.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as left), (_ as right)) =>
  (“ (1 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right <= 100000) ”
  &&  emp))
  (fun '((_ as left), (_ as right)) retval =>
  (“ (DigitStatistics left right retval ) ”
  &&  emp))
  F.
End WithCEnv.
End digit_statistics.
Module count_twos.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 100000) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (DecimalTwos (x))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 6) ”
  &&  emp))
  F.
End WithCEnv.
End count_twos.
End Specs.

Module FnPtrSpec.
Module digit_statistics.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "digit_statistics" ) ) Specs.digit_statistics.default.
End WithCEnv.
End digit_statistics.
Module count_twos.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_twos" ) ) Specs.count_twos.default.
End WithCEnv.
End count_twos.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
