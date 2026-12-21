From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsDeleteSortLink_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsDeleteSortLink_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsDeleteSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (x: Z),
ALL (t: Z),
ALL (o: Z),
ALL (g: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (l1: (@list (@DL_Node (@sortedLinkNode A)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkList"], void)%ctype
  (fun node =>
  (((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )))
  (fun node (_ : unit) =>
(orp
  (EX (v: Z)  (v_2: Z) ,
  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (t > g) ”
  &&  “ (v = 0) ”
  &&  “ (v_2 = 0) ”
  &&  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_2)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o))
(orp
  (EX (v_3: Z)  (v_4: Z) ,
  “ (t <> (unsigned_last_nbits ((-1)) (64))) ”
  &&  “ (t <= g) ”
  &&  “ (v_3 = 0) ”
  &&  “ (v_4 = 0) ”
  &&  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> o)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> v_3)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> v_4)
  **  ((@storesortedLinkNode A) storeA &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) ((unsigned_last_nbits ((-1)) (64)))) )
  **  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2)) )
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o))
  (“ (t = (unsigned_last_nbits ((-1)) (64))) ”
  &&  ((@store_sorted_dll A) storeA x ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (node))) (l2)))) )
  **  ((( &( "g_schedResponseTime" ) )) # UInt64  |-> g)
  **  ((( &( "OS_SCHED_MAX_RESPONSE_TIME" ) )) # UInt64  |-> o)))))
  F.
End WithCEnv.
End OsDeleteSortLink.
Module OsDeleteNodeSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module OsDeleteSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsDeleteSortLink" ) ) Specs.OsDeleteSortLink.default.
End WithCEnv.
End OsDeleteSortLink.
Module OsDeleteNodeSortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsDeleteNodeSortLink" ) ) Specs.OsDeleteNodeSortLink.default.
End WithCEnv.
End OsDeleteNodeSortLink.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsDeleteSortLink_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
