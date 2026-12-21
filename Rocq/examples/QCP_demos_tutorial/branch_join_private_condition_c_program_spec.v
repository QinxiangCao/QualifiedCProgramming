From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export branch_join_private_condition_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_lib.
Module Export ProgramPredicates := branch_join_private_condition_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module f.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (x > 0) ”
  &&  “ (x <= 715827882) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = 0) ”
  &&  emp))
  F.
End WithCEnv.
End f.
End Specs.

Module FnPtrSpec.
Module f.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "f" ) ) Specs.f.default.
End WithCEnv.
End f.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
