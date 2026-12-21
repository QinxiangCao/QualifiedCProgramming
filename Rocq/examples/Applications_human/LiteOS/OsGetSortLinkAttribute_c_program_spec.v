From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsGetSortLinkAttribute_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsGetSortLinkAttribute_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsGetSortLinkAttribute.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "SortLinkAttribute")%ctype :=
  fun F =>
ALL (u: Z),
HoareFun ([i32],  * struct "SortLinkAttribute")%ctype
  (fun type =>
  (“ (( &( "g_taskSortLink" ) ) <> 0) ”
  &&  “ (( &( "g_swtmrSortLink" ) ) <> 0) ”
  &&  “ (type = u) ”
  &&  emp))
  (fun type retval =>
(orp
  (“ (u <> 1) ”
  &&  “ (u <> 2) ”
  &&  “ (retval = 0) ”
  &&  “ (type = u) ”
  &&  emp)
(orp
  (“ (u = 2) ”
  &&  “ (retval = ( &( "g_swtmrSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp)
  (“ (u = 1) ”
  &&  “ (retval = ( &( "g_taskSortLink" ) )) ”
  &&  “ (type = u) ”
  &&  emp))))
  F.
End WithCEnv.
End OsGetSortLinkAttribute.
End Specs.

Module FnPtrSpec.
Module OsGetSortLinkAttribute.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsGetSortLinkAttribute" ) ) Specs.OsGetSortLinkAttribute.default.
End WithCEnv.
End OsGetSortLinkAttribute.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsGetSortLinkAttribute_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
