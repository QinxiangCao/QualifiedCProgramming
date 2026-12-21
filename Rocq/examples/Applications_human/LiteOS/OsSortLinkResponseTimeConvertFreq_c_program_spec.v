From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export OsSortLinkResponseTimeConvertFreq_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := OsSortLinkResponseTimeConvertFreq_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module OsSortLinkResponseTimeConvertFreq.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l1: (@list (@DL_Node (@sortedLinkNode Z)))),
ALL (l2: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([u64], void)%ctype
  (fun oldFreq =>
  (“ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg l1 )
  **  (store_swtmr_sorted_dll sg l2 )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun oldFreq (_ : unit) =>
  (“ (oldFreq <> 0) ”
  &&  (store_task_sorted_dll sg ((@updateNodeTime Z) (l1) (oldFreq) (n)) )
  **  (store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l2) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
End WithCEnv.
End OsSortLinkResponseTimeConvertFreq.
Module SortLinkNodeTimeUpdate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Definition swmtrSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
Definition taskSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_task_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
Definition highSpec : naive_C_Rules.Spec ([ * struct "SortLinkAttribute"; u64], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (n: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  (((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@updateNodeTime A) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.
End WithCEnv.
End SortLinkNodeTimeUpdate.
End Specs.

Module FnPtrSpec.
Module OsSortLinkResponseTimeConvertFreq.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "OsSortLinkResponseTimeConvertFreq" ) ) Specs.OsSortLinkResponseTimeConvertFreq.default.
End WithCEnv.
End OsSortLinkResponseTimeConvertFreq.
Module SortLinkNodeTimeUpdate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Definition swmtrSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.swmtrSpec.
Definition taskSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.taskSpec.
Definition highSpec : Assertion :=
  func_ptr_spec ( &( "SortLinkNodeTimeUpdate" ) ) Specs.SortLinkNodeTimeUpdate.highSpec.
End WithCEnv.
End SortLinkNodeTimeUpdate.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv OsSortLinkResponseTimeConvertFreq_c_program.ProgramArch.pointer_model}.
Definition SortLinkNodeTimeUpdate_sig : FuncSig := ([ * struct "SortLinkAttribute"; u64], void)%ctype.

Definition SortLinkNodeTimeUpdate_swmtrSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_swtmrSortLink" ) )) ”
  &&  (store_swtmr_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_swtmr_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

Definition SortLinkNodeTimeUpdate_taskSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL (n: Z),
ALL (sg: StableGlobVars),
ALL (l: (@list (@DL_Node (@sortedLinkNode Z)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  “ (sortLinkHead = ( &( "g_taskSortLink" ) )) ”
  &&  (store_task_sorted_dll sg l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  ((store_task_sorted_dll sg ((@updateNodeTime Z) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

Definition SortLinkNodeTimeUpdate_highSpec : naive_C_Rules.Spec SortLinkNodeTimeUpdate_sig :=
  fun F =>
ALL A : Type,
ALL (n: Z),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node (@sortedLinkNode A)))),
HoareFun ([ * struct "SortLinkAttribute"; u64], void)%ctype
  (fun '((_ as sortLinkHead), (_ as oldFreq)) =>
  (“ (oldFreq <> 0) ”
  &&  ((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") l )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  (fun '((_ as sortLinkHead), (_ as oldFreq)) (_ : unit) =>
  (((@store_sorted_dll A) storeA &(((RE_const (sortLinkHead) (FET_struct "SortLinkAttribute"))) ->ₛ "sortLink") ((@updateNodeTime A) (l) (oldFreq) (n)) )
  **  ((( &( "g_sysClock" ) )) # UInt64  |-> n)))
  F.

End NamedFunctionSpecs.
