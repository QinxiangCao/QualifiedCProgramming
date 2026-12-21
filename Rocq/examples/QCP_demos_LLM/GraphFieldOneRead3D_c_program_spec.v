From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export GraphFieldOneRead3D_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := GraphFieldOneRead3D_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module touch_graph_one_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphFieldOneRead3D_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "GraphBox"], void)%ctype :=
  fun F =>
ALL (cubes: (@list (@list (@list Z)))),
HoareFun ([ * struct "GraphBox"], void)%ctype
  (fun box =>
  (“ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )))
  (fun box (_ : unit) =>
  ((IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )))
  F.
End WithCEnv.
End touch_graph_one_read.
End Specs.

Module FnPtrSpec.
Module touch_graph_one_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphFieldOneRead3D_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_graph_one_read" ) ) Specs.touch_graph_one_read.default.
End WithCEnv.
End touch_graph_one_read.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphFieldOneRead3D_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
