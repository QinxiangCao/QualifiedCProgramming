From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export LOS_ListDelInit_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := LOS_ListDelInit_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module LOS_ListDelInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)
  **  ((@dllseg_shift A) storeA prev list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (list_2))) ((@nil (@DL_Node A)))) )))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA list_2 (@nil (@DL_Node A)) )
  **  (storeA list_2 a )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.
End WithCEnv.
End LOS_ListDelInit.
Module LOS_ListInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun list_2 =>
  (((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)))
  (fun list_2 (_ : unit) =>
  (((@store_dll A) storeA1 list_2 (@nil (@DL_Node A)) )))
  F.
End WithCEnv.
End LOS_ListInit.
Module LOS_ListDelete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  (fun node (_ : unit) =>
  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.
Definition mid_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (p: Z),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA1 node a )))
  F.
End WithCEnv.
End LOS_ListDelete.
End Specs.

Module FnPtrSpec.
Module LOS_ListDelInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelInit" ) ) Specs.LOS_ListDelInit.default.
End WithCEnv.
End LOS_ListDelInit.
Module LOS_ListInit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListInit" ) ) Specs.LOS_ListInit.default.
End WithCEnv.
End LOS_ListInit.
Module LOS_ListDelete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.low_level_spec.
Definition mid_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListDelete" ) ) Specs.LOS_ListDelete.mid_level_spec.
End WithCEnv.
End LOS_ListDelete.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv LOS_ListDelInit_c_program.ProgramArch.pointer_model}.
Definition LOS_ListDelete_sig : FuncSig := ([ * struct "LOS_DL_LIST"], void)%ctype.

Definition LOS_ListDelete_low_level_spec : naive_C_Rules.Spec LOS_ListDelete_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (prev: Z),
ALL (next: Z),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((@dllseg_shift A) storeA prev node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  (fun node (_ : unit) =>
  (((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA node a )
  **  ((&(((RE_const (prev) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> next)
  **  ((&(((RE_const (next) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> prev)))
  F.

Definition LOS_ListDelete_mid_level_spec : naive_C_Rules.Spec LOS_ListDelete_sig :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (p: Z),
ALL (a: A),
ALL (l1: (@list (@DL_Node A))),
ALL (l2: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST"], void)%ctype
  (fun node =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l2)))) )))
  (fun node (_ : unit) =>
  (((@store_dll A) storeA1 p ((@app (@DL_Node A)) (l1) (l2)) )
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |->_)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |->_)
  **  (storeA1 node a )))
  F.

End NamedFunctionSpecs.
