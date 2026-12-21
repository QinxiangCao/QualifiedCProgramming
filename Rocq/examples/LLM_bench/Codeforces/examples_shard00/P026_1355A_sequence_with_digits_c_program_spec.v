From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P026_1355A_sequence_with_digits_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_lib.
Module Export ProgramPredicates := P026_1355A_sequence_with_digits_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
ALL (a1: Z),
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as k)) =>
  (“ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (a = a1) ”
  &&  emp))
  (fun '((_ as a), (_ as k)) retval =>
  (“ (Spec a1 k retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module step.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 81) ”
  &&  “ (DigitRecurrenceStep x (x + retval ) ) ”
  &&  emp))
  F.
End WithCEnv.
End step.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module step.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "step" ) ) Specs.step.default.
End WithCEnv.
End step.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
