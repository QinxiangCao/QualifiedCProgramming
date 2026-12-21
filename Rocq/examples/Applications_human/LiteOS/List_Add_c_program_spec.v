From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.LiteOS Require Export List_Add_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.sortlink.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.dll.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.tick_backup.
Module Export ProgramPredicates := List_Add_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module LOS_ListHeadInsert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (a: A),
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.
End WithCEnv.
End LOS_ListHeadInsert.
Module LOS_ListTailInsert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((@store_dll A) storeA list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA list_2 ((@app (@DL_Node A)) (l) (((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))))) )))
  F.
End WithCEnv.
End LOS_ListTailInsert.
Module LOS_ListAdd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (list_pstNext: Z),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA1 list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.
End WithCEnv.
End LOS_ListAdd.
End Specs.

Module FnPtrSpec.
Module LOS_ListHeadInsert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListHeadInsert" ) ) Specs.LOS_ListHeadInsert.default.
End WithCEnv.
End LOS_ListHeadInsert.
Module LOS_ListTailInsert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "LOS_ListTailInsert" ) ) Specs.LOS_ListTailInsert.default.
End WithCEnv.
End LOS_ListTailInsert.
Module LOS_ListAdd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListAdd" ) ) Specs.LOS_ListAdd.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "LOS_ListAdd" ) ) Specs.LOS_ListAdd.high_level_spec.
End WithCEnv.
End LOS_ListAdd.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSortLinkList : @RecordLayoutSortLinkList CEnv List_Add_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST CEnv List_Add_c_program.ProgramArch.pointer_model}.
Definition LOS_ListAdd_sig : FuncSig := ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype.

Definition LOS_ListAdd_low_level_spec : naive_C_Rules.Spec LOS_ListAdd_sig :=
  fun F =>
ALL A : Type,
ALL (storeA: (Z -> (A -> Assertion))),
ALL (a: A),
ALL (list_pstNext: Z),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA node a )
  **  ((&(((RE_const (list_2) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> list_2)))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((&(((RE_const (list_pstNext) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> node)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> list_pstNext)
  **  ((@dllseg_shift A) storeA list_2 node ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) ((@nil (@DL_Node A)))) )))
  F.

Definition LOS_ListAdd_high_level_spec : naive_C_Rules.Spec LOS_ListAdd_sig :=
  fun F =>
ALL A : Type,
ALL (storeA1: (Z -> (A -> Assertion))),
ALL (l: (@list (@DL_Node A))),
ALL (a: A),
HoareFun ([ * struct "LOS_DL_LIST";  * struct "LOS_DL_LIST"], void)%ctype
  (fun '((_ as list_2), (_ as node)) =>
  (EX (pu: Z)  (un: Z) ,
  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstPrev")) # Ptr  |-> pu)
  **  ((&(((RE_const (node) (FET_struct "LOS_DL_LIST"))) ->ₛ "pstNext")) # Ptr  |-> un)
  **  (storeA1 node a )
  **  ((@store_dll A) storeA1 list_2 l )))
  (fun '((_ as list_2), (_ as node)) (_ : unit) =>
  (((@store_dll A) storeA1 list_2 ((@cons (@DL_Node A)) (((@Build_DL_Node A) (a) (node))) (l)) )))
  F.

End NamedFunctionSpecs.
