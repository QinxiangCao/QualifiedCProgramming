From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsAdd2SortLink_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsAdd2SortLink_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsAdd2SortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SortLinkList"; u64; u64; i32], void)%ctype :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (g: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkList"; u64; u64; i32], void)%ctype
  (fun '((_ as node), ((_ as startTime), ((_ as waitTicks), (_ as type)))) =>
  (EX (pu: Z)  (un: Z) ,
  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) <= ULLONG_MAX) ”
  &&  “ ((startTime + ((waitTicks * g ) ÷ 100 ) ) >= 0) ”
  &&  “ ((waitTicks * g ) <= ULLONG_MAX) ”
  &&  “ ((waitTicks * g ) >= 0) ”
  &&  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (storesortedLinkTaskNode task_store sg &(((RE_const (node) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )
  **  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> g)))
  (fun '((_ as node), ((_ as startTime), ((_ as waitTicks), (_ as type)))) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  ((( &( "g_sysClock" ) )) # UInt64  |-> g)
  **  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) ((startTime + ((waitTicks * g ) ÷ 100 ) )))) (node))) (l2)))) )))
  F.
End WithCEnv.
End OsAdd2SortLink.
Module OsAddNode2SortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Definition taskSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) (t))) (sortList))) (l2)))) )))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode A))))  (l2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  F.
End WithCEnv.
End OsAddNode2SortLink.
End Specs.

Module FnPtrSpec.
Module OsAdd2SortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsAdd2SortLink" ) ) Specs.OsAdd2SortLink.default.
End WithCEnv.
End OsAdd2SortLink.
Module OsAddNode2SortLink.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "OsAddNode2SortLink" ) ) Specs.OsAddNode2SortLink.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "OsAddNode2SortLink" ) ) Specs.OsAddNode2SortLink.highSpec.
End WithCEnv.
End OsAddNode2SortLink.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsAdd2SortLink_c_program.ProgramArch.pointer_model}.
Definition OsAddNode2SortLink_sig : FuncSig := ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype.

Definition OsAddNode2SortLink_taskSpec : naive_C_Rules.Spec OsAddNode2SortLink_sig :=
  fun F =>
ALL (a: Z),
ALL (t: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  (store_task_sorted_dll sg l )
  **  (storesortedLinkTaskNode task_store sg &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode Z) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode Z))))  (l2: (@list (@DL_Node (@sortedLinkNode Z)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (l2))) ”
  &&  (store_task_sorted_dll sg ((@app (@DL_Node (@sortedLinkNode Z))) (l1) (((@cons (@DL_Node (@sortedLinkNode Z))) (((@Build_DL_Node (@sortedLinkNode Z)) (((@mksortedLinkNode Z) (a) (t))) (sortList))) (l2)))) )))
  F.

Definition OsAddNode2SortLink_highSpec : naive_C_Rules.Spec OsAddNode2SortLink_sig :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (t: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute";  * struct "SortLinkList"], void)%ctype
  (fun '((_ as sortLinkHead), (_ as sortList)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode" .ₛ "pstNext")) # Ptr  |-> un)
  **  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((@storesortedLinkNode A) storeA &(((RE_const (sortList) (FET_struct "SortLinkList"))) ->ₛ "sortLinkNode") ((@mksortedLinkNode A) (a) (t)) )))
  (fun '((_ as sortLinkHead), (_ as sortList)) (_ : unit) =>
  (EX (l1: (@list (@DL_Node (@sortedLinkNode A))))  (l2: (@list (@DL_Node (@sortedLinkNode A)))) ,
  “ (l = ((@app (@DL_Node (@sortedLinkNode A))) (l1) (l2))) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@app (@DL_Node (@sortedLinkNode A))) (l1) (((@cons (@DL_Node (@sortedLinkNode A))) (((@Build_DL_Node (@sortedLinkNode A)) (((@mksortedLinkNode A) (a) (t))) (sortList))) (l2)))) )))
  F.

End NamedFunctionSpecs.
