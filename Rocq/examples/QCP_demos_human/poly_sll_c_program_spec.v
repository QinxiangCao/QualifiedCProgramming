From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export poly_sll_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.poly_sll_lib.
Module Export ProgramPredicates := poly_sll_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv poly_sll_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list A)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  (((@sll A) storeA p l )))
  (fun p retval =>
  (((@sll A) storeA retval ((@rev A) (l)) )))
  F.
End WithCEnv.
End reverse.
End Specs.

Module FnPtrSpec.
Module reverse.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv poly_sll_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End WithCEnv.
End reverse.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutlist : @RecordLayoutlist CEnv poly_sll_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
