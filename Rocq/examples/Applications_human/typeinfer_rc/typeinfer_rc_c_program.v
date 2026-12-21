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
Require Export SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "anonymous typeinfer_rc struct 4" then Some 4
    else if String.eqb name "anonymous typeinfer_rc struct 3" then Some 4
    else if String.eqb name "anonymous typeinfer_rc struct 2" then Some 8
    else if String.eqb name "anonymous typeinfer_rc struct 1" then Some 8
    else if String.eqb name "atype" then Some 16
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    if String.eqb name "anonymous typeinfer_rc union 1" then Some 8
    else None.

  Definition sizeof_enum_type (name : string) : option Z :=
    if String.eqb name "TypeOp" then Some 4
    else None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "atype" then Some 16
    else if String.eqb name "TypeOp" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some (COT_base (FET_enum "TypeOp"))
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some (COT_base (FET_union "anonymous typeinfer_rc union 1"))
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 2"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 3"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 4"))
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some (COT_base (FET_enum "TypeOp"))
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some (COT_base (FET_union "anonymous typeinfer_rc union 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 2"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 3"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 4"))
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some 4
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some 0
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some 8
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some 4
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some 0
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some 8
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some 0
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

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_4_535 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 4") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_3_501 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 3") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_2_464 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 2") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_1_427 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_atype_426 :
  sizeof_front_end_type (FET_struct "atype") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_typeinfer_rc_union_1_569 :
  sizeof_front_end_type (FET_union "anonymous typeinfer_rc union 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_enum_TypeOp_421 :
  sizeof_front_end_type (FET_enum "TypeOp") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_atype_426 :
  sizeof_front_end_type (FET_alias "atype") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_enum_tag_TypeOp_421 :
  sizeof_front_end_type (FET_alias "TypeOp") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_4_name_536 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_4_name_536 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_4_name_536 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 4")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_3_name_502 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_3_name_502 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_3_name_502 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 3")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_2_tfn_466 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_2_tfn_466 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_tfn_466 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_2_rand_465 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_2_rand_465 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_rand_465 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 2")) "rand")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_1_from_429 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_1_from_429 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_from_429 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 1")) "from")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_1_to_428 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_1_to_428 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_to_428 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 1")) "to")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_atype_refcnt_617 : forall base,
  field_address base (COT_base (FET_struct "atype")) "refcnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_refcnt_617 :
  CNotation.field_type (COT_base (FET_struct "atype")) "refcnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_refcnt_617 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "refcnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_atype_t_616 : forall base,
  field_address base (COT_base (FET_struct "atype")) "t" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_t_616 :
  CNotation.field_type (COT_base (FET_struct "atype")) "t" = COT_base (FET_enum "TypeOp").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_t_616 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "t")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_atype_d_615 : forall base,
  field_address base (COT_base (FET_struct "atype")) "d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_d_615 :
  CNotation.field_type (COT_base (FET_struct "atype")) "d" = COT_base (FET_union "anonymous typeinfer_rc union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_d_615 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_ARROW_573 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_ARROW_573 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = COT_base (FET_struct "anonymous typeinfer_rc struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW_573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "ARROW")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_APP_572 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_APP_572 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = COT_base (FET_struct "anonymous typeinfer_rc struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP_572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "APP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_VAR_571 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_VAR_571 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = COT_base (FET_struct "anonymous typeinfer_rc struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR_571 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_ATOM_570 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_ATOM_570 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = COT_base (FET_struct "anonymous typeinfer_rc struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM_570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "ATOM")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_535_536 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 4")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_535_536 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 4")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_535_536 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 4")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_501_502 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 3")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_501_502 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 3")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_501_502 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 3")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_464_466 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_464_466 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_464_466 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_464_465 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "rand" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_464_465 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "rand" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_464_465 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 2")) "rand")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_427_429 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "from" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_427_429 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "from" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_427_429 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 1")) "from")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_427_428 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "to" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_427_428 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "to" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_427_428 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 1")) "to")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_refcnt_426_617 : forall base,
  field_address base (COT_base (FET_alias "atype")) "refcnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_refcnt_426_617 :
  CNotation.field_type (COT_base (FET_alias "atype")) "refcnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_refcnt_426_617 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "refcnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_t_426_616 : forall base,
  field_address base (COT_base (FET_alias "atype")) "t" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_t_426_616 :
  CNotation.field_type (COT_base (FET_alias "atype")) "t" = COT_base (FET_enum "TypeOp").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_t_426_616 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "t")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_d_426_615 : forall base,
  field_address base (COT_base (FET_alias "atype")) "d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_d_426_615 :
  CNotation.field_type (COT_base (FET_alias "atype")) "d" = COT_base (FET_union "anonymous typeinfer_rc union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_d_426_615 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_569_573 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_569_573 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW" = COT_base (FET_struct "anonymous typeinfer_rc struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_569_573 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_569_572 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "APP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_569_572 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "APP" = COT_base (FET_struct "anonymous typeinfer_rc struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_569_572 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "APP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_569_571 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_569_571 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "VAR" = COT_base (FET_struct "anonymous typeinfer_rc struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_569_571 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_569_570 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_569_570 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM" = COT_base (FET_struct "anonymous typeinfer_rc struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_569_570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutatype : @RecordLayoutatype ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_h_program.RecordPredicates(Rules).
End RecordPredicates.
