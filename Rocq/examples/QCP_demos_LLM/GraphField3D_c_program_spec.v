From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_LLM Require Export GraphField3D_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := GraphField3D_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module touch_graph_plane.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "GraphBox"; i32], void)%ctype :=
  fun F =>
ALL (cubes: (@list (@list (@list Z)))),
HoareFun ([ * struct "GraphBox"; i32], void)%ctype
  (fun '((_ as box), (_ as layer)) =>
  (“ (0 <= layer) ”
  &&  “ (layer < 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )))
  (fun '((_ as box), (_ as layer)) (_ : unit) =>
  ((IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )))
  F.
End WithCEnv.
End touch_graph_plane.
Module touch_graph_direct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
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
End touch_graph_direct.
Module touch_plane.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_array (i32) (Some 4)); i32; i32], void)%ctype :=
  fun F =>
ALL (plane_rows: (@list (@list Z))),
HoareFun ([ * (CT_array (i32) (Some 4)); i32; i32], void)%ctype
  (fun '((_ as plane), ((_ as rows_count), (_ as cols_count))) =>
  (“ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )))
  (fun '((_ as plane), ((_ as rows_count), (_ as cols_count))) (_ : unit) =>
  ((IntArray2.full plane 3 4 plane_rows )))
  F.
End WithCEnv.
End touch_plane.
End Specs.

Module FnPtrSpec.
Module touch_graph_plane.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_graph_plane" ) ) Specs.touch_graph_plane.default.
End WithCEnv.
End touch_graph_plane.
Module touch_graph_direct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_graph_direct" ) ) Specs.touch_graph_direct.default.
End WithCEnv.
End touch_graph_direct.
Module touch_plane.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_plane" ) ) Specs.touch_plane.default.
End WithCEnv.
End touch_plane.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutGraphBox : @RecordLayoutGraphBox CEnv GraphField3D_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
