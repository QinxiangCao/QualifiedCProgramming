From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export LOS_ListInit_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := LOS_ListInit_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module LOS_ListInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )))
  F.
End WithCEnv.
End LOS_ListInit.
End Specs.

Module FnPtrSpec.
Module LOS_ListInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListInit" ) ) Specs.LOS_ListInit.default.
End WithCEnv.
End LOS_ListInit.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListInit_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
