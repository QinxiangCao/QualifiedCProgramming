From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.catalan_numbers Require Export catalan_numbers_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.catalan_numbers.catalan_numbers_lib.
Module Export ProgramPredicates := catalan_numbers_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  emp))
  (fun n retval =>
  (“ (StackSequenceCount n retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solve.
Module id.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as x), (_ as y))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= (n + 1 )) ”
  &&  emp))
  (fun '((_ as n), ((_ as x), (_ as y))) retval =>
  (“ (retval = ((x * (n + 1 ) ) + y )) ”
  &&  emp))
  F.
End WithCEnv.
End id.
End Specs.

Module FnPtrSpec.
Module solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End WithCEnv.
End solve.
Module id.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "id" ) ) Specs.id.default.
End WithCEnv.
End id.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
