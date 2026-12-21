From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export swap_simple5_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.int_pair_additional_lib.
Module Export ProgramPredicates := swap_simple5_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module swap_int_pair2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv swap_simple5_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_int_pair p y x )))
  F.
End WithCEnv.
End swap_int_pair2.
Module swap_int_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv swap_simple5_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_int_pair p y x )))
  F.
End WithCEnv.
End swap_int_pair.
End Specs.

Module FnPtrSpec.
Module swap_int_pair2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv swap_simple5_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_int_pair2" ) ) Specs.swap_int_pair2.default.
End WithCEnv.
End swap_int_pair2.
Module swap_int_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv swap_simple5_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_int_pair" ) ) Specs.swap_int_pair.default.
End WithCEnv.
End swap_int_pair.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv swap_simple5_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
