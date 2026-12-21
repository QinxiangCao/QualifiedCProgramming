From Stdlib Require Import ZArith Bool String List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.SL.PredModule Require Import PredRulesSig.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import CNotation.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "CORE_TIM_TYPE" then Some 16
    else if String.eqb name "ArchTickTimer" then Some 16
    else if String.eqb name "SortLinkAttribute" then Some 8
    else if String.eqb name "SortLinkList" then Some 16
    else if String.eqb name "LOS_DL_LIST" then Some 8
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "SortLinkAttribute" then Some 8
    else if String.eqb name "SortLinkList" then Some 16
    else if String.eqb name "LOS_DL_LIST" then Some 8
    else if String.eqb name "SortLinkType" then Some 4
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "CORE_TIM_TYPE" then Some 16
    else if String.eqb name "ArchTickTimer" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "ctrl") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "load") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "val") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "calib") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "freq") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "irqNum") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "periodMax") then Some (COT_base FET_uint64)
        else if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "sortLinkNode") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "responseTime") then Some (COT_base FET_uint64)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "sortLinkNode") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "responseTime") then Some (COT_base FET_uint64)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "ctrl") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "load") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "val") then Some (COT_base FET_uint)
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "calib") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "freq") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "irqNum") then Some (COT_base FET_uint)
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "periodMax") then Some (COT_base FET_uint64)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "ctrl") then Some 0
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "load") then Some 4
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "val") then Some 8
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "calib") then Some 12
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "freq") then Some 0
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "irqNum") then Some 4
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "periodMax") then Some 8
        else if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some 0
        else if andb (String.eqb record "SortLinkList") (String.eqb field "sortLinkNode") then Some 0
        else if andb (String.eqb record "SortLinkList") (String.eqb field "responseTime") then Some 8
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some 0
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some 4
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some 0
        else if andb (String.eqb record "SortLinkList") (String.eqb field "sortLinkNode") then Some 0
        else if andb (String.eqb record "SortLinkList") (String.eqb field "responseTime") then Some 8
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some 0
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some 4
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "ctrl") then Some 0
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "load") then Some 4
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "val") then Some 8
        else if andb (String.eqb record "CORE_TIM_TYPE") (String.eqb field "calib") then Some 12
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "freq") then Some 0
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "irqNum") then Some 4
        else if andb (String.eqb record "ArchTickTimer") (String.eqb field "periodMax") then Some 8
        else None
    | _ => None
    end.

End ProgramLayoutFragment.

Definition program_sizeof_struct_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_struct_type.

Definition program_sizeof_union_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_union_type.

Definition program_sizeof_enum_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_enum_type.

Definition program_sizeof_alias_type : string -> option Z :=
  sizeof_layout_lookup ProgramLayoutFragment.sizeof_alias_type.

Parameter program_variable_location : string -> positive.
Definition program_variable_address (x : string) : addr :=
  Z.pos (program_variable_location x).
Parameter program_variable_type : string -> c_object_type.

Definition program_field_type : c_object_type -> string -> option c_object_type :=
  field_type_lookup ProgramLayoutFragment.field_type.

Definition program_field_address : addr -> c_object_type -> string -> option addr :=
  field_address_lookup ProgramLayoutFragment.field_offset.

Definition ProgramCEnv : CEnv := {|
  layout_pointer_bytes := Some ProgramArch.ptr_size_Z;
  sizeof_struct_type := program_sizeof_struct_type;
  sizeof_union_type := program_sizeof_union_type;
  sizeof_enum_type := program_sizeof_enum_type;
  sizeof_alias_type := program_sizeof_alias_type;
  variable_address := program_variable_address;
  variable_type := program_variable_type;
  lookup_field_type := program_field_type;
  lookup_field_address := program_field_address
|}.
#[export] Existing Instance ProgramCEnv | 0.
#[export] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_CORE_TIM_TYPE_655 :
  sizeof_front_end_type (FET_struct "CORE_TIM_TYPE") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_ArchTickTimer_615 :
  sizeof_front_end_type (FET_struct "ArchTickTimer") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_SortLinkAttribute_572 :
  sizeof_front_end_type (FET_struct "SortLinkAttribute") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_SortLinkList_534 :
  sizeof_front_end_type (FET_struct "SortLinkList") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_LOS_DL_LIST_496 :
  sizeof_front_end_type (FET_struct "LOS_DL_LIST") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SortLinkAttribute_606 :
  sizeof_front_end_type (FET_alias "SortLinkAttribute") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SortLinkList_571 :
  sizeof_front_end_type (FET_alias "SortLinkList") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_LOS_DL_LIST_533 :
  sizeof_front_end_type (FET_alias "LOS_DL_LIST") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SortLinkType_495 :
  sizeof_front_end_type (FET_alias "SortLinkType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_CORE_TIM_TYPE_655 :
  sizeof_front_end_type (FET_alias "CORE_TIM_TYPE") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_ArchTickTimer_615 :
  sizeof_front_end_type (FET_alias "ArchTickTimer") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_CORE_TIM_TYPE_ctrl_659 : forall base,
  field_address base (COT_base (FET_struct "CORE_TIM_TYPE")) "ctrl" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_CORE_TIM_TYPE_ctrl_659 :
  CNotation.field_type (COT_base (FET_struct "CORE_TIM_TYPE")) "ctrl" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_CORE_TIM_TYPE_ctrl_659 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "CORE_TIM_TYPE")) "ctrl")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_CORE_TIM_TYPE_load_658 : forall base,
  field_address base (COT_base (FET_struct "CORE_TIM_TYPE")) "load" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_CORE_TIM_TYPE_load_658 :
  CNotation.field_type (COT_base (FET_struct "CORE_TIM_TYPE")) "load" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_CORE_TIM_TYPE_load_658 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "CORE_TIM_TYPE")) "load")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_CORE_TIM_TYPE_val_657 : forall base,
  field_address base (COT_base (FET_struct "CORE_TIM_TYPE")) "val" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_CORE_TIM_TYPE_val_657 :
  CNotation.field_type (COT_base (FET_struct "CORE_TIM_TYPE")) "val" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_CORE_TIM_TYPE_val_657 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "CORE_TIM_TYPE")) "val")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_CORE_TIM_TYPE_calib_656 : forall base,
  field_address base (COT_base (FET_struct "CORE_TIM_TYPE")) "calib" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_CORE_TIM_TYPE_calib_656 :
  CNotation.field_type (COT_base (FET_struct "CORE_TIM_TYPE")) "calib" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_CORE_TIM_TYPE_calib_656 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "CORE_TIM_TYPE")) "calib")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ArchTickTimer_freq_618 : forall base,
  field_address base (COT_base (FET_struct "ArchTickTimer")) "freq" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ArchTickTimer_freq_618 :
  CNotation.field_type (COT_base (FET_struct "ArchTickTimer")) "freq" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ArchTickTimer_freq_618 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ArchTickTimer")) "freq")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ArchTickTimer_irqNum_617 : forall base,
  field_address base (COT_base (FET_struct "ArchTickTimer")) "irqNum" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ArchTickTimer_irqNum_617 :
  CNotation.field_type (COT_base (FET_struct "ArchTickTimer")) "irqNum" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ArchTickTimer_irqNum_617 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ArchTickTimer")) "irqNum")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ArchTickTimer_periodMax_616 : forall base,
  field_address base (COT_base (FET_struct "ArchTickTimer")) "periodMax" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ArchTickTimer_periodMax_616 :
  CNotation.field_type (COT_base (FET_struct "ArchTickTimer")) "periodMax" = COT_base FET_uint64.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ArchTickTimer_periodMax_616 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ArchTickTimer")) "periodMax")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SortLinkAttribute_sortLink_573 : forall base,
  field_address base (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SortLinkAttribute_sortLink_573 :
  CNotation.field_type (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SortLinkAttribute_sortLink_573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SortLinkAttribute")) "sortLink")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SortLinkList_sortLinkNode_536 : forall base,
  field_address base (COT_base (FET_struct "SortLinkList")) "sortLinkNode" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SortLinkList_sortLinkNode_536 :
  CNotation.field_type (COT_base (FET_struct "SortLinkList")) "sortLinkNode" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SortLinkList_sortLinkNode_536 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SortLinkList")) "sortLinkNode")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SortLinkList_responseTime_535 : forall base,
  field_address base (COT_base (FET_struct "SortLinkList")) "responseTime" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SortLinkList_responseTime_535 :
  CNotation.field_type (COT_base (FET_struct "SortLinkList")) "responseTime" = COT_base FET_uint64.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SortLinkList_responseTime_535 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SortLinkList")) "responseTime")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_LOS_DL_LIST_pstPrev_498 : forall base,
  field_address base (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_LOS_DL_LIST_pstPrev_498 :
  CNotation.field_type (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_LOS_DL_LIST_pstPrev_498 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "LOS_DL_LIST")) "pstPrev")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_LOS_DL_LIST_pstNext_497 : forall base,
  field_address base (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_LOS_DL_LIST_pstNext_497 :
  CNotation.field_type (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_LOS_DL_LIST_pstNext_497 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "LOS_DL_LIST")) "pstNext")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkAttribute_sortLink_606_573 : forall base,
  field_address base (COT_base (FET_alias "SortLinkAttribute")) "sortLink" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkAttribute_sortLink_606_573 :
  CNotation.field_type (COT_base (FET_alias "SortLinkAttribute")) "sortLink" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkAttribute_sortLink_606_573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkAttribute")) "sortLink")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkList_sortLinkNode_571_536 : forall base,
  field_address base (COT_base (FET_alias "SortLinkList")) "sortLinkNode" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkList_sortLinkNode_571_536 :
  CNotation.field_type (COT_base (FET_alias "SortLinkList")) "sortLinkNode" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkList_sortLinkNode_571_536 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkList")) "sortLinkNode")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkList_responseTime_571_535 : forall base,
  field_address base (COT_base (FET_alias "SortLinkList")) "responseTime" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkList_responseTime_571_535 :
  CNotation.field_type (COT_base (FET_alias "SortLinkList")) "responseTime" = COT_base FET_uint64.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkList_responseTime_571_535 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkList")) "responseTime")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_LOS_DL_LIST_pstPrev_533_498 : forall base,
  field_address base (COT_base (FET_alias "LOS_DL_LIST")) "pstPrev" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_LOS_DL_LIST_pstPrev_533_498 :
  CNotation.field_type (COT_base (FET_alias "LOS_DL_LIST")) "pstPrev" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_LOS_DL_LIST_pstPrev_533_498 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "LOS_DL_LIST")) "pstPrev")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_LOS_DL_LIST_pstNext_533_497 : forall base,
  field_address base (COT_base (FET_alias "LOS_DL_LIST")) "pstNext" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_LOS_DL_LIST_pstNext_533_497 :
  CNotation.field_type (COT_base (FET_alias "LOS_DL_LIST")) "pstNext" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_LOS_DL_LIST_pstNext_533_497 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "LOS_DL_LIST")) "pstNext")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_CORE_TIM_TYPE_ctrl_655_659 : forall base,
  field_address base (COT_base (FET_alias "CORE_TIM_TYPE")) "ctrl" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_CORE_TIM_TYPE_ctrl_655_659 :
  CNotation.field_type (COT_base (FET_alias "CORE_TIM_TYPE")) "ctrl" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_CORE_TIM_TYPE_ctrl_655_659 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "CORE_TIM_TYPE")) "ctrl")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_CORE_TIM_TYPE_load_655_658 : forall base,
  field_address base (COT_base (FET_alias "CORE_TIM_TYPE")) "load" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_CORE_TIM_TYPE_load_655_658 :
  CNotation.field_type (COT_base (FET_alias "CORE_TIM_TYPE")) "load" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_CORE_TIM_TYPE_load_655_658 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "CORE_TIM_TYPE")) "load")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_CORE_TIM_TYPE_val_655_657 : forall base,
  field_address base (COT_base (FET_alias "CORE_TIM_TYPE")) "val" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_CORE_TIM_TYPE_val_655_657 :
  CNotation.field_type (COT_base (FET_alias "CORE_TIM_TYPE")) "val" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_CORE_TIM_TYPE_val_655_657 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "CORE_TIM_TYPE")) "val")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_CORE_TIM_TYPE_calib_655_656 : forall base,
  field_address base (COT_base (FET_alias "CORE_TIM_TYPE")) "calib" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_CORE_TIM_TYPE_calib_655_656 :
  CNotation.field_type (COT_base (FET_alias "CORE_TIM_TYPE")) "calib" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_CORE_TIM_TYPE_calib_655_656 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "CORE_TIM_TYPE")) "calib")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ArchTickTimer_freq_615_618 : forall base,
  field_address base (COT_base (FET_alias "ArchTickTimer")) "freq" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ArchTickTimer_freq_615_618 :
  CNotation.field_type (COT_base (FET_alias "ArchTickTimer")) "freq" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ArchTickTimer_freq_615_618 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ArchTickTimer")) "freq")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ArchTickTimer_irqNum_615_617 : forall base,
  field_address base (COT_base (FET_alias "ArchTickTimer")) "irqNum" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ArchTickTimer_irqNum_615_617 :
  CNotation.field_type (COT_base (FET_alias "ArchTickTimer")) "irqNum" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ArchTickTimer_irqNum_615_617 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ArchTickTimer")) "irqNum")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ArchTickTimer_periodMax_615_616 : forall base,
  field_address base (COT_base (FET_alias "ArchTickTimer")) "periodMax" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ArchTickTimer_periodMax_615_616 :
  CNotation.field_type (COT_base (FET_alias "ArchTickTimer")) "periodMax" = COT_base FET_uint64.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ArchTickTimer_periodMax_615_616 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ArchTickTimer")) "periodMax")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutCORE_TIM_TYPE `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutCORE_TIM_TYPE_sizeof : sizeof_front_end_type_opt (FET_struct "CORE_TIM_TYPE") = Some 16;
  RecordLayoutCORE_TIM_TYPE_type_ctrl : field_type_opt (COT_base (FET_struct "CORE_TIM_TYPE")) "ctrl" = Some (COT_base FET_uint);
  RecordLayoutCORE_TIM_TYPE_address_ctrl : forall x, field_address_opt x (COT_base (FET_struct "CORE_TIM_TYPE")) "ctrl" = Some (x + 0);
  RecordLayoutCORE_TIM_TYPE_type_load : field_type_opt (COT_base (FET_struct "CORE_TIM_TYPE")) "load" = Some (COT_base FET_uint);
  RecordLayoutCORE_TIM_TYPE_address_load : forall x, field_address_opt x (COT_base (FET_struct "CORE_TIM_TYPE")) "load" = Some (x + 4);
  RecordLayoutCORE_TIM_TYPE_type_val : field_type_opt (COT_base (FET_struct "CORE_TIM_TYPE")) "val" = Some (COT_base FET_uint);
  RecordLayoutCORE_TIM_TYPE_address_val : forall x, field_address_opt x (COT_base (FET_struct "CORE_TIM_TYPE")) "val" = Some (x + 8);
  RecordLayoutCORE_TIM_TYPE_type_calib : field_type_opt (COT_base (FET_struct "CORE_TIM_TYPE")) "calib" = Some (COT_base FET_uint);
  RecordLayoutCORE_TIM_TYPE_address_calib : forall x, field_address_opt x (COT_base (FET_struct "CORE_TIM_TYPE")) "calib" = Some (x + 12)
}.

Section RecordLayoutCORE_TIM_TYPEFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutCORE_TIM_TYPE recordCEnv arch}.
Lemma record_eval_addr_expr_struct_CORE_TIM_TYPE_ctrl (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "CORE_TIM_TYPE")) "ctrl")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "CORE_TIM_TYPE")) "ctrl" = x + 0).
  unfold field_address. rewrite (@RecordLayoutCORE_TIM_TYPE_address_ctrl recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_CORE_TIM_TYPE_load (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "CORE_TIM_TYPE")) "load")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "CORE_TIM_TYPE")) "load" = x + 4).
  unfold field_address. rewrite (@RecordLayoutCORE_TIM_TYPE_address_load recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_CORE_TIM_TYPE_val (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "CORE_TIM_TYPE")) "val")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "CORE_TIM_TYPE")) "val" = x + 8).
  unfold field_address. rewrite (@RecordLayoutCORE_TIM_TYPE_address_val recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_CORE_TIM_TYPE_calib (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "CORE_TIM_TYPE")) "calib")) = x + 12.
Proof.
  change (field_address x (COT_base (FET_struct "CORE_TIM_TYPE")) "calib" = x + 12).
  unfold field_address. rewrite (@RecordLayoutCORE_TIM_TYPE_address_calib recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutCORE_TIM_TYPEFacts.

#[export] Instance program_RecordLayoutCORE_TIM_TYPE : @RecordLayoutCORE_TIM_TYPE ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutArchTickTimer `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutArchTickTimer_sizeof : sizeof_front_end_type_opt (FET_struct "ArchTickTimer") = Some 16;
  RecordLayoutArchTickTimer_type_freq : field_type_opt (COT_base (FET_struct "ArchTickTimer")) "freq" = Some (COT_base FET_uint);
  RecordLayoutArchTickTimer_address_freq : forall x, field_address_opt x (COT_base (FET_struct "ArchTickTimer")) "freq" = Some (x + 0);
  RecordLayoutArchTickTimer_type_irqNum : field_type_opt (COT_base (FET_struct "ArchTickTimer")) "irqNum" = Some (COT_base FET_uint);
  RecordLayoutArchTickTimer_address_irqNum : forall x, field_address_opt x (COT_base (FET_struct "ArchTickTimer")) "irqNum" = Some (x + 4);
  RecordLayoutArchTickTimer_type_periodMax : field_type_opt (COT_base (FET_struct "ArchTickTimer")) "periodMax" = Some (COT_base FET_uint64);
  RecordLayoutArchTickTimer_address_periodMax : forall x, field_address_opt x (COT_base (FET_struct "ArchTickTimer")) "periodMax" = Some (x + 8)
}.

Section RecordLayoutArchTickTimerFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutArchTickTimer recordCEnv arch}.
Lemma record_eval_addr_expr_struct_ArchTickTimer_freq (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ArchTickTimer")) "freq")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "ArchTickTimer")) "freq" = x + 0).
  unfold field_address. rewrite (@RecordLayoutArchTickTimer_address_freq recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_ArchTickTimer_irqNum (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ArchTickTimer")) "irqNum")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "ArchTickTimer")) "irqNum" = x + 4).
  unfold field_address. rewrite (@RecordLayoutArchTickTimer_address_irqNum recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_ArchTickTimer_periodMax (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ArchTickTimer")) "periodMax")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "ArchTickTimer")) "periodMax" = x + 8).
  unfold field_address. rewrite (@RecordLayoutArchTickTimer_address_periodMax recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutArchTickTimerFacts.

#[export] Instance program_RecordLayoutArchTickTimer : @RecordLayoutArchTickTimer ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutLOS_DL_LIST `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutLOS_DL_LIST_sizeof : sizeof_front_end_type_opt (FET_struct "LOS_DL_LIST") = Some 8;
  RecordLayoutLOS_DL_LIST_type_pstPrev : field_type_opt (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = Some (COT_base FET_ptr);
  RecordLayoutLOS_DL_LIST_address_pstPrev : forall x, field_address_opt x (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = Some (x + 0);
  RecordLayoutLOS_DL_LIST_type_pstNext : field_type_opt (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = Some (COT_base FET_ptr);
  RecordLayoutLOS_DL_LIST_address_pstNext : forall x, field_address_opt x (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = Some (x + 4)
}.

Section RecordLayoutLOS_DL_LISTFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutLOS_DL_LIST recordCEnv arch}.
Lemma record_eval_addr_expr_struct_LOS_DL_LIST_pstPrev (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "LOS_DL_LIST")) "pstPrev")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = x + 0).
  unfold field_address. rewrite (@RecordLayoutLOS_DL_LIST_address_pstPrev recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_LOS_DL_LIST_pstNext (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "LOS_DL_LIST")) "pstNext")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = x + 4).
  unfold field_address. rewrite (@RecordLayoutLOS_DL_LIST_address_pstNext recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutLOS_DL_LISTFacts.

#[export] Instance program_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutSortLinkAttribute `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutSortLinkAttribute_sizeof : sizeof_front_end_type_opt (FET_struct "SortLinkAttribute") = Some 8;
  RecordLayoutSortLinkAttribute_type_sortLink : field_type_opt (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = Some (COT_base (FET_struct "LOS_DL_LIST"));
  RecordLayoutSortLinkAttribute_address_sortLink : forall x, field_address_opt x (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = Some (x + 0);
  RecordLayoutSortLinkAttribute_dep_RecordLayoutLOS_DL_LIST : RecordLayoutLOS_DL_LIST
}.

#[export] Existing Instance RecordLayoutSortLinkAttribute_dep_RecordLayoutLOS_DL_LIST.
Section RecordLayoutSortLinkAttributeFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutSortLinkAttribute recordCEnv arch}.
Lemma record_eval_addr_expr_struct_SortLinkAttribute_sortLink (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SortLinkAttribute")) "sortLink")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = x + 0).
  unfold field_address. rewrite (@RecordLayoutSortLinkAttribute_address_sortLink recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutSortLinkAttributeFacts.

#[export] Instance program_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

Class RecordLayoutSortLinkList `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutSortLinkList_sizeof : sizeof_front_end_type_opt (FET_struct "SortLinkList") = Some 16;
  RecordLayoutSortLinkList_type_sortLinkNode : field_type_opt (COT_base (FET_struct "SortLinkList")) "sortLinkNode" = Some (COT_base (FET_struct "LOS_DL_LIST"));
  RecordLayoutSortLinkList_address_sortLinkNode : forall x, field_address_opt x (COT_base (FET_struct "SortLinkList")) "sortLinkNode" = Some (x + 0);
  RecordLayoutSortLinkList_type_responseTime : field_type_opt (COT_base (FET_struct "SortLinkList")) "responseTime" = Some (COT_base FET_uint64);
  RecordLayoutSortLinkList_address_responseTime : forall x, field_address_opt x (COT_base (FET_struct "SortLinkList")) "responseTime" = Some (x + 8);
  RecordLayoutSortLinkList_dep_RecordLayoutLOS_DL_LIST : RecordLayoutLOS_DL_LIST
}.

#[export] Existing Instance RecordLayoutSortLinkList_dep_RecordLayoutLOS_DL_LIST.
Section RecordLayoutSortLinkListFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutSortLinkList recordCEnv arch}.
Lemma record_eval_addr_expr_struct_SortLinkList_sortLinkNode (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SortLinkList")) "sortLinkNode")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "SortLinkList")) "sortLinkNode" = x + 0).
  unfold field_address. rewrite (@RecordLayoutSortLinkList_address_sortLinkNode recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_SortLinkList_responseTime (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SortLinkList")) "responseTime")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "SortLinkList")) "responseTime" = x + 8).
  unfold field_address. rewrite (@RecordLayoutSortLinkList_address_responseTime recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutSortLinkListFacts.

#[export] Instance program_RecordLayoutSortLinkList : @RecordLayoutSortLinkList ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
End RecordPredicates.
