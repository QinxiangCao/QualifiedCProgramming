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
Require Export SimpleC.EE.Applications_human.los_sortlink_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "SortLinkAttribute" then Some 8
    else if String.eqb name "anonymous los_sortlink struct 1" then Some 16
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
    else if String.eqb name "UINTPTR" then Some 4
    else if String.eqb name "CHAR" then Some 1
    else if String.eqb name "INT32" then Some 4
    else if String.eqb name "UINT64" then Some 8
    else if String.eqb name "UINT32" then Some 4
    else if String.eqb name "UINT16" then Some 2
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "sortLinkNode") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "responseTime") then Some (COT_base (FET_alias "UINT64"))
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "sortLinkNode") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "SortLinkList") (String.eqb field "responseTime") then Some (COT_base (FET_alias "UINT64"))
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstPrev") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "LOS_DL_LIST") (String.eqb field "pstNext") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "sortLinkNode") then Some (COT_base (FET_struct "LOS_DL_LIST"))
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "responseTime") then Some (COT_base (FET_alias "UINT64"))
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "SortLinkAttribute") (String.eqb field "sortLink") then Some 0
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "sortLinkNode") then Some 0
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "responseTime") then Some 8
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
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "sortLinkNode") then Some 0
        else if andb (String.eqb record "anonymous los_sortlink struct 1") (String.eqb field "responseTime") then Some 8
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

Lemma sizeof_struct_SortLinkAttribute_571 :
  sizeof_front_end_type (FET_struct "SortLinkAttribute") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_los_sortlink_struct_1_533 :
  sizeof_front_end_type (FET_struct "anonymous los_sortlink struct 1") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_LOS_DL_LIST_462 :
  sizeof_front_end_type (FET_struct "LOS_DL_LIST") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SortLinkAttribute_605 :
  sizeof_front_end_type (FET_alias "SortLinkAttribute") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SortLinkList_570 :
  sizeof_front_end_type (FET_alias "SortLinkList") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_LOS_DL_LIST_499 :
  sizeof_front_end_type (FET_alias "LOS_DL_LIST") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_UINTPTR_426 :
  sizeof_front_end_type (FET_alias "UINTPTR") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_CHAR_425 :
  sizeof_front_end_type (FET_alias "CHAR") = 1.
Proof. reflexivity. Qed.

Lemma sizeof_alias_INT32_424 :
  sizeof_front_end_type (FET_alias "INT32") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_UINT64_423 :
  sizeof_front_end_type (FET_alias "UINT64") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_UINT32_422 :
  sizeof_front_end_type (FET_alias "UINT32") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_UINT16_421 :
  sizeof_front_end_type (FET_alias "UINT16") = 2.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_SortLinkAttribute_sortLink_572 : forall base,
  field_address base (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SortLinkAttribute_sortLink_572 :
  CNotation.field_type (COT_base (FET_struct "SortLinkAttribute")) "sortLink" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SortLinkAttribute_sortLink_572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SortLinkAttribute")) "sortLink")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_los_sortlink_struct_1_sortLinkNode_535 : forall base,
  field_address base (COT_base (FET_struct "anonymous los_sortlink struct 1")) "sortLinkNode" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_los_sortlink_struct_1_sortLinkNode_535 :
  CNotation.field_type (COT_base (FET_struct "anonymous los_sortlink struct 1")) "sortLinkNode" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_los_sortlink_struct_1_sortLinkNode_535 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous los_sortlink struct 1")) "sortLinkNode")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_los_sortlink_struct_1_responseTime_534 : forall base,
  field_address base (COT_base (FET_struct "anonymous los_sortlink struct 1")) "responseTime" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_los_sortlink_struct_1_responseTime_534 :
  CNotation.field_type (COT_base (FET_struct "anonymous los_sortlink struct 1")) "responseTime" = COT_base (FET_alias "UINT64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_los_sortlink_struct_1_responseTime_534 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous los_sortlink struct 1")) "responseTime")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_LOS_DL_LIST_pstPrev_464 : forall base,
  field_address base (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_LOS_DL_LIST_pstPrev_464 :
  CNotation.field_type (COT_base (FET_struct "LOS_DL_LIST")) "pstPrev" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_LOS_DL_LIST_pstPrev_464 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "LOS_DL_LIST")) "pstPrev")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_LOS_DL_LIST_pstNext_463 : forall base,
  field_address base (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_LOS_DL_LIST_pstNext_463 :
  CNotation.field_type (COT_base (FET_struct "LOS_DL_LIST")) "pstNext" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_LOS_DL_LIST_pstNext_463 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "LOS_DL_LIST")) "pstNext")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkAttribute_sortLink_605_572 : forall base,
  field_address base (COT_base (FET_alias "SortLinkAttribute")) "sortLink" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkAttribute_sortLink_605_572 :
  CNotation.field_type (COT_base (FET_alias "SortLinkAttribute")) "sortLink" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkAttribute_sortLink_605_572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkAttribute")) "sortLink")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkList_sortLinkNode_570_535 : forall base,
  field_address base (COT_base (FET_alias "SortLinkList")) "sortLinkNode" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkList_sortLinkNode_570_535 :
  CNotation.field_type (COT_base (FET_alias "SortLinkList")) "sortLinkNode" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkList_sortLinkNode_570_535 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkList")) "sortLinkNode")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SortLinkList_responseTime_570_534 : forall base,
  field_address base (COT_base (FET_alias "SortLinkList")) "responseTime" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SortLinkList_responseTime_570_534 :
  CNotation.field_type (COT_base (FET_alias "SortLinkList")) "responseTime" = COT_base (FET_alias "UINT64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SortLinkList_responseTime_570_534 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SortLinkList")) "responseTime")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_LOS_DL_LIST_pstPrev_499_464 : forall base,
  field_address base (COT_base (FET_alias "LOS_DL_LIST")) "pstPrev" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_LOS_DL_LIST_pstPrev_499_464 :
  CNotation.field_type (COT_base (FET_alias "LOS_DL_LIST")) "pstPrev" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_LOS_DL_LIST_pstPrev_499_464 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "LOS_DL_LIST")) "pstPrev")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_LOS_DL_LIST_pstNext_499_463 : forall base,
  field_address base (COT_base (FET_alias "LOS_DL_LIST")) "pstNext" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_LOS_DL_LIST_pstNext_499_463 :
  CNotation.field_type (COT_base (FET_alias "LOS_DL_LIST")) "pstNext" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_LOS_DL_LIST_pstNext_499_463 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "LOS_DL_LIST")) "pstNext")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_los_sortlink_struct_1_sortLinkNode_533_535 : forall base,
  field_address base (COT_base (FET_alias "anonymous los_sortlink struct 1")) "sortLinkNode" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_los_sortlink_struct_1_sortLinkNode_533_535 :
  CNotation.field_type (COT_base (FET_alias "anonymous los_sortlink struct 1")) "sortLinkNode" = COT_base (FET_struct "LOS_DL_LIST").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_los_sortlink_struct_1_sortLinkNode_533_535 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous los_sortlink struct 1")) "sortLinkNode")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_los_sortlink_struct_1_responseTime_533_534 : forall base,
  field_address base (COT_base (FET_alias "anonymous los_sortlink struct 1")) "responseTime" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_los_sortlink_struct_1_responseTime_533_534 :
  CNotation.field_type (COT_base (FET_alias "anonymous los_sortlink struct 1")) "responseTime" = COT_base (FET_alias "UINT64").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_los_sortlink_struct_1_responseTime_533_534 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous los_sortlink struct 1")) "responseTime")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutLOS_DL_LIST : @RecordLayoutLOS_DL_LIST ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutSortLinkAttribute : @RecordLayoutSortLinkAttribute ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutAnonymous_los_sortlink_S1 : @RecordLayoutAnonymous_los_sortlink_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.los_sortlink_h_program.RecordPredicates(Rules).
End RecordPredicates.
