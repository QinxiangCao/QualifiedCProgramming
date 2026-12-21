From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse Require Export linear_modular_inverse_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_lib.
Module Export ProgramPredicates := linear_modular_inverse_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module linear_modular_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as p), (_ as inverse)) =>
  (“ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  (IntArray.undef_seg inverse 1 p )))
  (fun '((_ as p), (_ as inverse)) (_ : unit) =>
  (EX (values: (@list Z)) ,
  “ (ModularInversePrefix p p values ) ”
  &&  (IntArray.seg inverse 1 p values )))
  F.
End WithCEnv.
End linear_modular_inverse.
End Specs.

Module FnPtrSpec.
Module linear_modular_inverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "linear_modular_inverse" ) ) Specs.linear_modular_inverse.default.
End WithCEnv.
End linear_modular_inverse.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
