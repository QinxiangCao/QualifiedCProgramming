From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsDeleteNodeSortLink_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsDeleteNodeSortLink_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsDeleteNodeSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (x: Z),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (l1: (@list (@DL_Node (@sortedLinkNode A)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkList"], void)%ctype
  (fun sortList =>
  (((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  (fun sortList (_ : unit) =>
  (EX (v: Z)  (v_2: Z) ,
  “ (v = 0) ”
  &&  “ (v_2 = 0) ”
  &&  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )))
  F.
End WithCEnv.
End OsDeleteNodeSortLink.
Module LOS_ListDelete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (x: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA x ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (EX (node_pstPrev: Z)  (node_pstNext: Z) ,
  “ (node_pstPrev = 0) ”
  &&  “ (node_pstNext = 0) ”
  &&  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node_pstPrev)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> node_pstNext)
  **  (storeA node a )
  **  ((@store_dll A) storeA x ((@app (@DL_Node A)) (l1) (l2)) )))
  F.
End WithCEnv.
End LOS_ListDelete.
End Specs.

Module FnPtrSpec.
Module OsDeleteNodeSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsDeleteNodeSortLink" ) ) Specs.OsDeleteNodeSortLink.default.
End WithCEnv.
End OsDeleteNodeSortLink.
Module LOS_ListDelete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.default.
End WithCEnv.
End LOS_ListDelete.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteNodeSortLink_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
