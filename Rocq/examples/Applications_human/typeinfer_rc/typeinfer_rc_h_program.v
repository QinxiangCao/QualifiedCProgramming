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
    if String.eqb name "atype" then Some 16
    else if String.eqb name "anonymous typeinfer_rc struct 4" then Some 4
    else if String.eqb name "anonymous typeinfer_rc struct 3" then Some 4
    else if String.eqb name "anonymous typeinfer_rc struct 2" then Some 8
    else if String.eqb name "anonymous typeinfer_rc struct 1" then Some 8
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    if String.eqb name "anonymous typeinfer_rc union 1" then Some 8
    else None.

  Definition sizeof_enum_type (name : string) : option Z :=
    if String.eqb name "TypeOp" then Some 4
    else None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "atype" then Some 16
    else if String.eqb name "TypeOp" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some (COT_base (FET_enum "TypeOp"))
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some (COT_base (FET_union "anonymous typeinfer_rc union 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 2"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 3"))
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some (COT_base (FET_struct "anonymous typeinfer_rc struct 4"))
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some (COT_base (FET_enum "TypeOp"))
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some (COT_base (FET_union "anonymous typeinfer_rc union 1"))
        else if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some (COT_base FET_ptr)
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
        if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some 0
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some 8
        else if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some 4
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some 4
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ARROW") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "APP") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "VAR") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc union 1") (String.eqb field "ATOM") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "atype") (String.eqb field "refcnt") then Some 0
        else if andb (String.eqb record "atype") (String.eqb field "t") then Some 4
        else if andb (String.eqb record "atype") (String.eqb field "d") then Some 8
        else if andb (String.eqb record "anonymous typeinfer_rc struct 4") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 3") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "tfn") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 2") (String.eqb field "rand") then Some 4
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "from") then Some 0
        else if andb (String.eqb record "anonymous typeinfer_rc struct 1") (String.eqb field "to") then Some 4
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
#[local] Existing Instance ProgramCEnv | 0.
#[local] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_atype_5 :
  sizeof_front_end_type (FET_struct "atype") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_4_4 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 4") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_3_3 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 3") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_2_2 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 2") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_typeinfer_rc_struct_1_1 :
  sizeof_front_end_type (FET_struct "anonymous typeinfer_rc struct 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_typeinfer_rc_union_1_1 :
  sizeof_front_end_type (FET_union "anonymous typeinfer_rc union 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_enum_TypeOp_1 :
  sizeof_front_end_type (FET_enum "TypeOp") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_atype_5 :
  sizeof_front_end_type (FET_alias "atype") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_enum_tag_TypeOp_1 :
  sizeof_front_end_type (FET_alias "TypeOp") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_atype_refcnt_1 : forall base,
  field_address base (COT_base (FET_struct "atype")) "refcnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_refcnt_1 :
  CNotation.field_type (COT_base (FET_struct "atype")) "refcnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_refcnt_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "refcnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_atype_t_2 : forall base,
  field_address base (COT_base (FET_struct "atype")) "t" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_t_2 :
  CNotation.field_type (COT_base (FET_struct "atype")) "t" = COT_base (FET_enum "TypeOp").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_t_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "t")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_atype_d_3 : forall base,
  field_address base (COT_base (FET_struct "atype")) "d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_atype_d_3 :
  CNotation.field_type (COT_base (FET_struct "atype")) "d" = COT_base (FET_union "anonymous typeinfer_rc union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_atype_d_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "atype")) "d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_4_name_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_4_name_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_4_name_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 4")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_3_name_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_3_name_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_3_name_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 3")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_2_tfn_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_2_tfn_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_tfn_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_2_rand_2 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_2_rand_2 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_rand_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 2")) "rand")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_1_from_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_1_from_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_from_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 1")) "from")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_typeinfer_rc_struct_1_to_2 : forall base,
  field_address base (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_typeinfer_rc_struct_1_to_2 :
  CNotation.field_type (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_to_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous typeinfer_rc struct 1")) "to")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_ARROW_1 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_ARROW_1 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = COT_base (FET_struct "anonymous typeinfer_rc struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "ARROW")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_APP_2 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_APP_2 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = COT_base (FET_struct "anonymous typeinfer_rc struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "APP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_VAR_3 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_VAR_3 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = COT_base (FET_struct "anonymous typeinfer_rc struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_typeinfer_rc_union_1_ATOM_4 : forall base,
  field_address base (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_typeinfer_rc_union_1_ATOM_4 :
  CNotation.field_type (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = COT_base (FET_struct "anonymous typeinfer_rc struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous typeinfer_rc union 1")) "ATOM")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_refcnt_5_1 : forall base,
  field_address base (COT_base (FET_alias "atype")) "refcnt" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_refcnt_5_1 :
  CNotation.field_type (COT_base (FET_alias "atype")) "refcnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_refcnt_5_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "refcnt")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_t_5_2 : forall base,
  field_address base (COT_base (FET_alias "atype")) "t" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_t_5_2 :
  CNotation.field_type (COT_base (FET_alias "atype")) "t" = COT_base (FET_enum "TypeOp").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_t_5_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "t")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_atype_d_5_3 : forall base,
  field_address base (COT_base (FET_alias "atype")) "d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_atype_d_5_3 :
  CNotation.field_type (COT_base (FET_alias "atype")) "d" = COT_base (FET_union "anonymous typeinfer_rc union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_atype_d_5_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "atype")) "d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_4_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 4")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_4_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 4")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_4_name_4_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 4")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_3_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 3")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_3_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 3")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_3_name_3_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 3")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_2_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_2_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_2_tfn_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 2")) "tfn")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_2_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "rand" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_2_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 2")) "rand" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_2_rand_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 2")) "rand")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_1_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "from" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_1_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "from" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_1_from_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 1")) "from")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_1_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "to" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_1_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc struct 1")) "to" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_typeinfer_rc_struct_1_to_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc struct 1")) "to")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_1_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_1_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW" = COT_base (FET_struct "anonymous typeinfer_rc struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_ARROW_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "ARROW")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_1_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "APP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_1_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "APP" = COT_base (FET_struct "anonymous typeinfer_rc struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_APP_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "APP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_1_3 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_1_3 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "VAR" = COT_base (FET_struct "anonymous typeinfer_rc struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_VAR_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_1_4 : forall base,
  field_address base (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_1_4 :
  CNotation.field_type (COT_base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM" = COT_base (FET_struct "anonymous typeinfer_rc struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_typeinfer_rc_union_1_ATOM_1_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous typeinfer_rc union 1")) "ATOM")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutAnonymous_typeinfer_rc_S1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_typeinfer_rc_S1_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous typeinfer_rc struct 1") = Some 8;
  RecordLayoutAnonymous_typeinfer_rc_S1_type_from : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_typeinfer_rc_S1_address_from : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_S1_type_to : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_typeinfer_rc_S1_address_to : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = Some (x + 4)
}.

Section RecordLayoutAnonymous_typeinfer_rc_S1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S1 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_from (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 1")) "from")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "from" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S1_address_from recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_to (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 1")) "to")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 1")) "to" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S1_address_to recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_typeinfer_rc_S1Facts.

Record RecordAnonymous_typeinfer_rc_S1 : Type := make_record_anonymous_typeinfer_rc_s1 {
  Anonymous_typeinfer_rc_S1_from : Z;
  Anonymous_typeinfer_rc_S1_to : Z
}.

Definition zero_record_anonymous_typeinfer_rc_s1 : RecordAnonymous_typeinfer_rc_S1 :=
  make_record_anonymous_typeinfer_rc_s1 0 0.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_typeinfer_rc_S2 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_typeinfer_rc_S2_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous typeinfer_rc struct 2") = Some 8;
  RecordLayoutAnonymous_typeinfer_rc_S2_type_tfn : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_typeinfer_rc_S2_address_tfn : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_S2_type_rand : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_typeinfer_rc_S2_address_rand : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = Some (x + 4)
}.

Section RecordLayoutAnonymous_typeinfer_rc_S2Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S2 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_tfn (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 2")) "tfn")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "tfn" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S2_address_tfn recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_rand (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 2")) "rand")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 2")) "rand" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S2_address_rand recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_typeinfer_rc_S2Facts.

Record RecordAnonymous_typeinfer_rc_S2 : Type := make_record_anonymous_typeinfer_rc_s2 {
  Anonymous_typeinfer_rc_S2_tfn : Z;
  Anonymous_typeinfer_rc_S2_rand : Z
}.

Definition zero_record_anonymous_typeinfer_rc_s2 : RecordAnonymous_typeinfer_rc_S2 :=
  make_record_anonymous_typeinfer_rc_s2 0 0.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_typeinfer_rc_S3 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_typeinfer_rc_S3_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous typeinfer_rc struct 3") = Some 4;
  RecordLayoutAnonymous_typeinfer_rc_S3_type_name : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = Some (COT_base FET_int);
  RecordLayoutAnonymous_typeinfer_rc_S3_address_name : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = Some (x + 0)
}.

Section RecordLayoutAnonymous_typeinfer_rc_S3Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S3 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_3_name (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 3")) "name")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 3")) "name" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S3_address_name recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_typeinfer_rc_S3Facts.

Record RecordAnonymous_typeinfer_rc_S3 : Type := make_record_anonymous_typeinfer_rc_s3 {
  Anonymous_typeinfer_rc_S3_name : Z
}.

Definition zero_record_anonymous_typeinfer_rc_s3 : RecordAnonymous_typeinfer_rc_S3 :=
  make_record_anonymous_typeinfer_rc_s3 0.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_typeinfer_rc_S4 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_typeinfer_rc_S4_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous typeinfer_rc struct 4") = Some 4;
  RecordLayoutAnonymous_typeinfer_rc_S4_type_name : field_type_opt (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = Some (COT_base FET_int);
  RecordLayoutAnonymous_typeinfer_rc_S4_address_name : forall x, field_address_opt x (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = Some (x + 0)
}.

Section RecordLayoutAnonymous_typeinfer_rc_S4Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S4 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_4_name (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous typeinfer_rc struct 4")) "name")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous typeinfer_rc struct 4")) "name" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_S4_address_name recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_typeinfer_rc_S4Facts.

Record RecordAnonymous_typeinfer_rc_S4 : Type := make_record_anonymous_typeinfer_rc_s4 {
  Anonymous_typeinfer_rc_S4_name : Z
}.

Definition zero_record_anonymous_typeinfer_rc_s4 : RecordAnonymous_typeinfer_rc_S4 :=
  make_record_anonymous_typeinfer_rc_s4 0.

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_typeinfer_rc_U1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_typeinfer_rc_U1_sizeof : sizeof_front_end_type_opt (FET_union "anonymous typeinfer_rc union 1") = Some 8;
  RecordLayoutAnonymous_typeinfer_rc_U1_type_ARROW : field_type_opt (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = Some (COT_base (FET_struct "anonymous typeinfer_rc struct 1"));
  RecordLayoutAnonymous_typeinfer_rc_U1_address_ARROW : forall x, field_address_opt x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_U1_type_APP : field_type_opt (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = Some (COT_base (FET_struct "anonymous typeinfer_rc struct 2"));
  RecordLayoutAnonymous_typeinfer_rc_U1_address_APP : forall x, field_address_opt x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_U1_type_VAR : field_type_opt (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = Some (COT_base (FET_struct "anonymous typeinfer_rc struct 3"));
  RecordLayoutAnonymous_typeinfer_rc_U1_address_VAR : forall x, field_address_opt x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_U1_type_ATOM : field_type_opt (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = Some (COT_base (FET_struct "anonymous typeinfer_rc struct 4"));
  RecordLayoutAnonymous_typeinfer_rc_U1_address_ATOM : forall x, field_address_opt x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = Some (x + 0);
  RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S1 : RecordLayoutAnonymous_typeinfer_rc_S1;
  RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S2 : RecordLayoutAnonymous_typeinfer_rc_S2;
  RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S3 : RecordLayoutAnonymous_typeinfer_rc_S3;
  RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S4 : RecordLayoutAnonymous_typeinfer_rc_S4
}.

#[export] Existing Instance RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S1.
#[export] Existing Instance RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S2.
#[export] Existing Instance RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S3.
#[export] Existing Instance RecordLayoutAnonymous_typeinfer_rc_U1_dep_RecordLayoutAnonymous_typeinfer_rc_S4.
Section RecordLayoutAnonymous_typeinfer_rc_U1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv arch}.
Lemma record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous typeinfer_rc union 1")) "ARROW")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ARROW" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_U1_address_ARROW recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous typeinfer_rc union 1")) "APP")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "APP" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_U1_address_APP recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous typeinfer_rc union 1")) "VAR")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "VAR" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_U1_address_VAR recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous typeinfer_rc union 1")) "ATOM")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous typeinfer_rc union 1")) "ATOM" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_typeinfer_rc_U1_address_ATOM recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_typeinfer_rc_U1Facts.

Inductive RecordAnonymous_typeinfer_rc_U1 : Type :=
  | union_anonymous_typeinfer_rc_u1_arrow : RecordAnonymous_typeinfer_rc_S1 -> RecordAnonymous_typeinfer_rc_U1
  | union_anonymous_typeinfer_rc_u1_app : RecordAnonymous_typeinfer_rc_S2 -> RecordAnonymous_typeinfer_rc_U1
  | union_anonymous_typeinfer_rc_u1_var : RecordAnonymous_typeinfer_rc_S3 -> RecordAnonymous_typeinfer_rc_U1
  | union_anonymous_typeinfer_rc_u1_atom : RecordAnonymous_typeinfer_rc_S4 -> RecordAnonymous_typeinfer_rc_U1.

Definition zero_record_anonymous_typeinfer_rc_u1 : RecordAnonymous_typeinfer_rc_U1 :=
  union_anonymous_typeinfer_rc_u1_arrow (zero_record_anonymous_typeinfer_rc_s1).

#[export] Instance program_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

Class RecordLayoutatype `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutatype_sizeof : sizeof_front_end_type_opt (FET_struct "atype") = Some 16;
  RecordLayoutatype_type_refcnt : field_type_opt (COT_base (FET_struct "atype")) "refcnt" = Some (COT_base FET_int);
  RecordLayoutatype_address_refcnt : forall x, field_address_opt x (COT_base (FET_struct "atype")) "refcnt" = Some (x + 0);
  RecordLayoutatype_type_t : field_type_opt (COT_base (FET_struct "atype")) "t" = Some (COT_base (FET_enum "TypeOp"));
  RecordLayoutatype_address_t : forall x, field_address_opt x (COT_base (FET_struct "atype")) "t" = Some (x + 4);
  RecordLayoutatype_type_d : field_type_opt (COT_base (FET_struct "atype")) "d" = Some (COT_base (FET_union "anonymous typeinfer_rc union 1"));
  RecordLayoutatype_address_d : forall x, field_address_opt x (COT_base (FET_struct "atype")) "d" = Some (x + 8);
  RecordLayoutatype_dep_RecordLayoutAnonymous_typeinfer_rc_U1 : RecordLayoutAnonymous_typeinfer_rc_U1
}.

#[export] Existing Instance RecordLayoutatype_dep_RecordLayoutAnonymous_typeinfer_rc_U1.
Section RecordLayoutatypeFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutatype recordCEnv arch}.
Lemma record_eval_addr_expr_struct_atype_refcnt (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "atype")) "refcnt")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "atype")) "refcnt" = x + 0).
  unfold field_address. rewrite (@RecordLayoutatype_address_refcnt recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_atype_t (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "atype")) "t")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "atype")) "t" = x + 4).
  unfold field_address. rewrite (@RecordLayoutatype_address_t recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_atype_d (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "atype")) "d")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "atype")) "d" = x + 8).
  unfold field_address. rewrite (@RecordLayoutatype_address_d recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutatypeFacts.

Record Recordatype : Type := make_record_atype {
  atype_refcnt : Z;
  atype_t : Z;
  atype_d : RecordAnonymous_typeinfer_rc_U1
}.

Definition zero_record_atype : Recordatype :=
  make_record_atype 0 0 (zero_record_anonymous_typeinfer_rc_u1).

#[export] Instance program_RecordLayoutatype : @RecordLayoutatype ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance : Inhabited Recordatype :=
  {| inhabitant := zero_record_atype |}.

#[export] Instance : Inhabited RecordAnonymous_typeinfer_rc_S4 :=
  {| inhabitant := zero_record_anonymous_typeinfer_rc_s4 |}.

#[export] Instance : Inhabited RecordAnonymous_typeinfer_rc_S3 :=
  {| inhabitant := zero_record_anonymous_typeinfer_rc_s3 |}.

#[export] Instance : Inhabited RecordAnonymous_typeinfer_rc_S2 :=
  {| inhabitant := zero_record_anonymous_typeinfer_rc_s2 |}.

#[export] Instance : Inhabited RecordAnonymous_typeinfer_rc_S1 :=
  {| inhabitant := zero_record_anonymous_typeinfer_rc_s1 |}.

#[export] Instance : Inhabited RecordAnonymous_typeinfer_rc_U1 :=
  {| inhabitant := zero_record_anonymous_typeinfer_rc_u1 |}.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Section Anonymous_typeinfer_rc_S1Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_typeinfer_rc_S1 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_typeinfer_rc_S1_to_align : forall x,
  StructPaddingAnonymous_typeinfer_rc_S1 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_typeinfer_rc_S1.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_typeinfer_rc_S1 (x : Z) (v : RecordAnonymous_typeinfer_rc_S1) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 1")) "from"))) # Ptr  |-> v.(Anonymous_typeinfer_rc_S1_from)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 1")) "to"))) # Ptr  |-> v.(Anonymous_typeinfer_rc_S1_to)) **
  (StructPaddingAnonymous_typeinfer_rc_S1 x).

Definition UndefStructPredAnonymous_typeinfer_rc_S1 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 1")) "from"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 1")) "to"))) # Ptr  |->_) **
  (StructPaddingAnonymous_typeinfer_rc_S1 x).

Lemma store_PredAnonymous_typeinfer_rc_S1_to_undef : forall x v,
  StructPredAnonymous_typeinfer_rc_S1 x v |-- UndefStructPredAnonymous_typeinfer_rc_S1 x.
Proof.
  intros.
  unfold StructPredAnonymous_typeinfer_rc_S1, UndefStructPredAnonymous_typeinfer_rc_S1.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_typeinfer_rc_S1_to_align : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S1 x |-- store_align_n 8.
Proof.
  intros.
  unfold UndefStructPredAnonymous_typeinfer_rc_S1.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingAnonymous_typeinfer_rc_S1.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (ptr_size_Z) (nil))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (ptr_size_Z) (nil))) with 8 by (simpl store_align_chunks_size; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_typeinfer_rc_S1_to_align : forall x v,
  StructPredAnonymous_typeinfer_rc_S1 x v |-- store_align_n 8.
Proof.
  intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S1_to_undef.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_align.
  cancel.
Qed.

End Anonymous_typeinfer_rc_S1Predicates.

Module StoreStructAnonymous_typeinfer_rc_S1AsElement.
  Definition A := RecordAnonymous_typeinfer_rc_S1.
  Definition sizeA := 8.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S1 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_typeinfer_rc_S1 -> Assertion :=
    StructPredAnonymous_typeinfer_rc_S1.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_typeinfer_rc_S1.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_typeinfer_rc_S1_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_typeinfer_rc_S1_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_typeinfer_rc_S1AsElement.

Lemma StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq : StoreStructAnonymous_typeinfer_rc_S1AsElement.sizeA = 8.
Proof.
  unfold StoreStructAnonymous_typeinfer_rc_S1AsElement.sizeA.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructAnonymous_typeinfer_rc_S1Array.
  Import StoreStructAnonymous_typeinfer_rc_S1AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S1 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_typeinfer_rc_S1AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_typeinfer_rc_S1AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_typeinfer_rc_S1 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_typeinfer_rc_S1 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_typeinfer_rc_S1 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_typeinfer_rc_S1 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_typeinfer_rc_S1 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S1 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_typeinfer_rc_S1 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_typeinfer_rc_S1 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_typeinfer_rc_S1 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S1AsElement.cell StoreStructAnonymous_typeinfer_rc_S1AsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End StructAnonymous_typeinfer_rc_S1Array.

Section Anonymous_typeinfer_rc_S1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_typeinfer_rc_S1_to_uchar_full : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S1 x |-- UCharArray.undef_full x 8.
Proof.
  intros. unfold UndefStructPredAnonymous_typeinfer_rc_S1, StructPaddingAnonymous_typeinfer_rc_S1.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_from; try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_to; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S1 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 8 |-- UndefStructPredAnonymous_typeinfer_rc_S1 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (nil)))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_typeinfer_rc_S1, StructPaddingAnonymous_typeinfer_rc_S1. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_from; try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_1_to; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_ptr (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_typeinfer_rc_S1ByteProofs.

Section Anonymous_typeinfer_rc_S2Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S2 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_typeinfer_rc_S2 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_typeinfer_rc_S2_to_align : forall x,
  StructPaddingAnonymous_typeinfer_rc_S2 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_typeinfer_rc_S2.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_typeinfer_rc_S2 (x : Z) (v : RecordAnonymous_typeinfer_rc_S2) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 2")) "tfn"))) # Ptr  |-> v.(Anonymous_typeinfer_rc_S2_tfn)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 2")) "rand"))) # Ptr  |-> v.(Anonymous_typeinfer_rc_S2_rand)) **
  (StructPaddingAnonymous_typeinfer_rc_S2 x).

Definition UndefStructPredAnonymous_typeinfer_rc_S2 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 2")) "tfn"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 2")) "rand"))) # Ptr  |->_) **
  (StructPaddingAnonymous_typeinfer_rc_S2 x).

Lemma store_PredAnonymous_typeinfer_rc_S2_to_undef : forall x v,
  StructPredAnonymous_typeinfer_rc_S2 x v |-- UndefStructPredAnonymous_typeinfer_rc_S2 x.
Proof.
  intros.
  unfold StructPredAnonymous_typeinfer_rc_S2, UndefStructPredAnonymous_typeinfer_rc_S2.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_typeinfer_rc_S2_to_align : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S2 x |-- store_align_n 8.
Proof.
  intros.
  unfold UndefStructPredAnonymous_typeinfer_rc_S2.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingAnonymous_typeinfer_rc_S2.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (ptr_size_Z) (nil))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (ptr_size_Z) (nil))) with 8 by (simpl store_align_chunks_size; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_typeinfer_rc_S2_to_align : forall x v,
  StructPredAnonymous_typeinfer_rc_S2 x v |-- store_align_n 8.
Proof.
  intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S2_to_undef.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_align.
  cancel.
Qed.

End Anonymous_typeinfer_rc_S2Predicates.

Module StoreStructAnonymous_typeinfer_rc_S2AsElement.
  Definition A := RecordAnonymous_typeinfer_rc_S2.
  Definition sizeA := 8.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S2 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_typeinfer_rc_S2 -> Assertion :=
    StructPredAnonymous_typeinfer_rc_S2.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_typeinfer_rc_S2.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_typeinfer_rc_S2_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_typeinfer_rc_S2_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_typeinfer_rc_S2AsElement.

Lemma StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq : StoreStructAnonymous_typeinfer_rc_S2AsElement.sizeA = 8.
Proof.
  unfold StoreStructAnonymous_typeinfer_rc_S2AsElement.sizeA.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructAnonymous_typeinfer_rc_S2Array.
  Import StoreStructAnonymous_typeinfer_rc_S2AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S2 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_typeinfer_rc_S2AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_typeinfer_rc_S2AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_typeinfer_rc_S2 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_typeinfer_rc_S2 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_typeinfer_rc_S2 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_typeinfer_rc_S2 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_typeinfer_rc_S2 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S2 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_typeinfer_rc_S2 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_typeinfer_rc_S2 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_typeinfer_rc_S2 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S2AsElement.cell StoreStructAnonymous_typeinfer_rc_S2AsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End StructAnonymous_typeinfer_rc_S2Array.

Section Anonymous_typeinfer_rc_S2ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S2 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_typeinfer_rc_S2_to_uchar_full : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S2 x |-- UCharArray.undef_full x 8.
Proof.
  intros. unfold UndefStructPredAnonymous_typeinfer_rc_S2, StructPaddingAnonymous_typeinfer_rc_S2.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_tfn; try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_rand; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S2 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 8 |-- UndefStructPredAnonymous_typeinfer_rc_S2 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (nil)))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_typeinfer_rc_S2, StructPaddingAnonymous_typeinfer_rc_S2. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_tfn; try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_2_rand; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_ptr (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_typeinfer_rc_S2ByteProofs.

Section Anonymous_typeinfer_rc_S3Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S3 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_typeinfer_rc_S3 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_typeinfer_rc_S3_to_align : forall x,
  StructPaddingAnonymous_typeinfer_rc_S3 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_typeinfer_rc_S3.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_typeinfer_rc_S3 (x : Z) (v : RecordAnonymous_typeinfer_rc_S3) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 3")) "name"))) # Int  |-> v.(Anonymous_typeinfer_rc_S3_name)) **
  (StructPaddingAnonymous_typeinfer_rc_S3 x).

Definition UndefStructPredAnonymous_typeinfer_rc_S3 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 3")) "name"))) # Int  |->_) **
  (StructPaddingAnonymous_typeinfer_rc_S3 x).

Lemma store_PredAnonymous_typeinfer_rc_S3_to_undef : forall x v,
  StructPredAnonymous_typeinfer_rc_S3 x v |-- UndefStructPredAnonymous_typeinfer_rc_S3 x.
Proof.
  intros.
  unfold StructPredAnonymous_typeinfer_rc_S3, UndefStructPredAnonymous_typeinfer_rc_S3.
  sep_apply store_int_undef_store_int.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_typeinfer_rc_S3_to_align : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S3 x |-- store_align_n 4.
Proof.
  intros.
  unfold UndefStructPredAnonymous_typeinfer_rc_S3.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  unfold StructPaddingAnonymous_typeinfer_rc_S3.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (4 * 1) (nil)).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (4 * 1) (nil)) with 4 by (simpl store_align_chunks_size; try rewrite sizeof_int; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_typeinfer_rc_S3_to_align : forall x v,
  StructPredAnonymous_typeinfer_rc_S3 x v |-- store_align_n 4.
Proof.
  intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S3_to_undef.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_align.
  cancel.
Qed.

End Anonymous_typeinfer_rc_S3Predicates.

Module StoreStructAnonymous_typeinfer_rc_S3AsElement.
  Definition A := RecordAnonymous_typeinfer_rc_S3.
  Definition sizeA := 4.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S3 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_typeinfer_rc_S3 -> Assertion :=
    StructPredAnonymous_typeinfer_rc_S3.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_typeinfer_rc_S3.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_typeinfer_rc_S3_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_typeinfer_rc_S3_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_typeinfer_rc_S3AsElement.

Lemma StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq : StoreStructAnonymous_typeinfer_rc_S3AsElement.sizeA = 4.
Proof.
  unfold StoreStructAnonymous_typeinfer_rc_S3AsElement.sizeA.
try rewrite sizeof_int;   lia.
Qed.

Module StructAnonymous_typeinfer_rc_S3Array.
  Import StoreStructAnonymous_typeinfer_rc_S3AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S3 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_typeinfer_rc_S3AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_typeinfer_rc_S3AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_typeinfer_rc_S3 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_typeinfer_rc_S3 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_typeinfer_rc_S3 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_typeinfer_rc_S3 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_typeinfer_rc_S3 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S3 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_typeinfer_rc_S3 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_typeinfer_rc_S3 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_typeinfer_rc_S3 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S3AsElement.cell StoreStructAnonymous_typeinfer_rc_S3AsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End StructAnonymous_typeinfer_rc_S3Array.

Section Anonymous_typeinfer_rc_S3ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S3 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_typeinfer_rc_S3_to_uchar_full : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S3 x |-- UCharArray.undef_full x 4.
Proof.
  intros. unfold UndefStructPredAnonymous_typeinfer_rc_S3, StructPaddingAnonymous_typeinfer_rc_S3.
  sep_apply union_undef_int_to_uchar_full.
  try rewrite sizeof_int; 
  try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_3_name; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (nil))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S3 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 4 |-- UndefStructPredAnonymous_typeinfer_rc_S3 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (nil))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (nil))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_typeinfer_rc_S3, StructPaddingAnonymous_typeinfer_rc_S3. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_3_name; try lia.
    try replace (x + 0) with x by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_typeinfer_rc_S3ByteProofs.

Section Anonymous_typeinfer_rc_S4Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S4 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_typeinfer_rc_S4 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_typeinfer_rc_S4_to_align : forall x,
  StructPaddingAnonymous_typeinfer_rc_S4 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_typeinfer_rc_S4.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_typeinfer_rc_S4 (x : Z) (v : RecordAnonymous_typeinfer_rc_S4) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 4")) "name"))) # Int  |-> v.(Anonymous_typeinfer_rc_S4_name)) **
  (StructPaddingAnonymous_typeinfer_rc_S4 x).

Definition UndefStructPredAnonymous_typeinfer_rc_S4 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous typeinfer_rc struct 4")) "name"))) # Int  |->_) **
  (StructPaddingAnonymous_typeinfer_rc_S4 x).

Lemma store_PredAnonymous_typeinfer_rc_S4_to_undef : forall x v,
  StructPredAnonymous_typeinfer_rc_S4 x v |-- UndefStructPredAnonymous_typeinfer_rc_S4 x.
Proof.
  intros.
  unfold StructPredAnonymous_typeinfer_rc_S4, UndefStructPredAnonymous_typeinfer_rc_S4.
  sep_apply store_int_undef_store_int.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_typeinfer_rc_S4_to_align : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S4 x |-- store_align_n 4.
Proof.
  intros.
  unfold UndefStructPredAnonymous_typeinfer_rc_S4.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  unfold StructPaddingAnonymous_typeinfer_rc_S4.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (4 * 1) (nil)).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (4 * 1) (nil)) with 4 by (simpl store_align_chunks_size; try rewrite sizeof_int; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_typeinfer_rc_S4_to_align : forall x v,
  StructPredAnonymous_typeinfer_rc_S4 x v |-- store_align_n 4.
Proof.
  intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S4_to_undef.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_align.
  cancel.
Qed.

End Anonymous_typeinfer_rc_S4Predicates.

Module StoreStructAnonymous_typeinfer_rc_S4AsElement.
  Definition A := RecordAnonymous_typeinfer_rc_S4.
  Definition sizeA := 4.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S4 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_typeinfer_rc_S4 -> Assertion :=
    StructPredAnonymous_typeinfer_rc_S4.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_typeinfer_rc_S4.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_typeinfer_rc_S4_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_typeinfer_rc_S4_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_typeinfer_rc_S4AsElement.

Lemma StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq : StoreStructAnonymous_typeinfer_rc_S4AsElement.sizeA = 4.
Proof.
  unfold StoreStructAnonymous_typeinfer_rc_S4AsElement.sizeA.
try rewrite sizeof_int;   lia.
Qed.

Module StructAnonymous_typeinfer_rc_S4Array.
  Import StoreStructAnonymous_typeinfer_rc_S4AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S4 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_typeinfer_rc_S4AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_typeinfer_rc_S4AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_typeinfer_rc_S4 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_typeinfer_rc_S4 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_typeinfer_rc_S4 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_typeinfer_rc_S4 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_typeinfer_rc_S4 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_typeinfer_rc_S4 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_typeinfer_rc_S4 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_typeinfer_rc_S4 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_typeinfer_rc_S4 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_typeinfer_rc_S4AsElement.cell StoreStructAnonymous_typeinfer_rc_S4AsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End StructAnonymous_typeinfer_rc_S4Array.

Section Anonymous_typeinfer_rc_S4ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_S4 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_typeinfer_rc_S4_to_uchar_full : forall x,
  UndefStructPredAnonymous_typeinfer_rc_S4 x |-- UCharArray.undef_full x 4.
Proof.
  intros. unfold UndefStructPredAnonymous_typeinfer_rc_S4, StructPaddingAnonymous_typeinfer_rc_S4.
  sep_apply union_undef_int_to_uchar_full.
  try rewrite sizeof_int; 
  try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_4_name; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (nil))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S4 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 4 |-- UndefStructPredAnonymous_typeinfer_rc_S4 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (nil))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (nil))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_typeinfer_rc_S4, StructPaddingAnonymous_typeinfer_rc_S4. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_typeinfer_rc_struct_4_name; try lia.
    try replace (x + 0) with x by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_typeinfer_rc_S4ByteProofs.

Section Anonymous_typeinfer_rc_U1Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition UnionPaddingAnonymous_typeinfer_rc_U1Size (v : RecordAnonymous_typeinfer_rc_U1) : Z :=
  match v with
  | union_anonymous_typeinfer_rc_u1_arrow _ => 0
  | union_anonymous_typeinfer_rc_u1_app _ => 0
  | union_anonymous_typeinfer_rc_u1_var _ => 4
  | union_anonymous_typeinfer_rc_u1_atom _ => 4
  end.

Definition UnionPaddingAnonymous_typeinfer_rc_U1 (x : Z) (v : RecordAnonymous_typeinfer_rc_U1) : Assertion :=
  andp (coq_prop (aligned 4 x)) (
  match v with
  | union_anonymous_typeinfer_rc_u1_arrow _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW"))) + 8) 0
  | union_anonymous_typeinfer_rc_u1_app _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP"))) + 8) 0
  | union_anonymous_typeinfer_rc_u1_var _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR"))) + 4) 4
  | union_anonymous_typeinfer_rc_u1_atom _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM"))) + 4) 4
  end).

Lemma UnionPaddingAnonymous_typeinfer_rc_U1_to_align : forall x v,
  UnionPaddingAnonymous_typeinfer_rc_U1 x v |-- store_align_n (UnionPaddingAnonymous_typeinfer_rc_U1Size v).
Proof.
  intros. destruct v as [arrow_v | app_v | var_v | atom_v].
  - unfold UnionPaddingAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (0 * 1) with 0 by lia.
    entailer!.
  - unfold UnionPaddingAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (0 * 1) with 0 by lia.
    entailer!.
  - unfold UnionPaddingAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (4 * 1) with 4 by lia.
    entailer!.
  - unfold UnionPaddingAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (4 * 1) with 4 by lia.
    entailer!.
Qed.

Definition UnionPredAnonymous_typeinfer_rc_U1 (x : Z) (v : RecordAnonymous_typeinfer_rc_U1) : Assertion :=
  match v with
  | union_anonymous_typeinfer_rc_u1_arrow arrow_v =>
      (StructPredAnonymous_typeinfer_rc_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW"))) arrow_v) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow arrow_v))
  | union_anonymous_typeinfer_rc_u1_app app_v =>
      (StructPredAnonymous_typeinfer_rc_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP"))) app_v) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app app_v))
  | union_anonymous_typeinfer_rc_u1_var var_v =>
      (StructPredAnonymous_typeinfer_rc_S3 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR"))) var_v) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var var_v))
  | union_anonymous_typeinfer_rc_u1_atom atom_v =>
      (StructPredAnonymous_typeinfer_rc_S4 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM"))) atom_v) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom atom_v))
  end.

Definition ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 (x : Z) (active : RecordAnonymous_typeinfer_rc_U1) : Assertion :=
  match active with
  | union_anonymous_typeinfer_rc_u1_arrow arrow_v =>
      (UndefStructPredAnonymous_typeinfer_rc_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW")))) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow arrow_v))
  | union_anonymous_typeinfer_rc_u1_app app_v =>
      (UndefStructPredAnonymous_typeinfer_rc_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP")))) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app app_v))
  | union_anonymous_typeinfer_rc_u1_var var_v =>
      (UndefStructPredAnonymous_typeinfer_rc_S3 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR")))) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var var_v))
  | union_anonymous_typeinfer_rc_u1_atom atom_v =>
      (UndefStructPredAnonymous_typeinfer_rc_S4 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM")))) **
        (UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom atom_v))
  end.

Definition UndefUnionPredAnonymous_typeinfer_rc_U1 (x : Z) : Assertion :=
  EX active : RecordAnonymous_typeinfer_rc_U1, ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 x active.

Lemma store_PredAnonymous_typeinfer_rc_U1_to_undef : forall x v,
  UnionPredAnonymous_typeinfer_rc_U1 x v |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1.
  destruct v as [arrow_v | app_v | var_v | atom_v].
  - Exists (union_anonymous_typeinfer_rc_u1_arrow arrow_v).
    unfold UnionPredAnonymous_typeinfer_rc_U1, ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1.
    Intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S1_to_undef.
    entailer!.
  - Exists (union_anonymous_typeinfer_rc_u1_app app_v).
    unfold UnionPredAnonymous_typeinfer_rc_U1, ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1.
    Intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S2_to_undef.
    entailer!.
  - Exists (union_anonymous_typeinfer_rc_u1_var var_v).
    unfold UnionPredAnonymous_typeinfer_rc_U1, ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1.
    Intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S3_to_undef.
    entailer!.
  - Exists (union_anonymous_typeinfer_rc_u1_atom atom_v).
    unfold UnionPredAnonymous_typeinfer_rc_U1, ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1.
    Intros.
  sep_apply store_PredAnonymous_typeinfer_rc_S4_to_undef.
    entailer!.
Qed.

Lemma undefstore_PredAnonymous_typeinfer_rc_U1_to_align : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- store_align_n 8.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  destruct active as [arrow_v | app_v | var_v | atom_v].
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_align.
    sep_apply UnionPaddingAnonymous_typeinfer_rc_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_typeinfer_rc_U1Size (union_anonymous_typeinfer_rc_u1_arrow arrow_v)) (8)).
    change (store_align_n 8 |-- store_align_n 8).
    entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_align.
    sep_apply UnionPaddingAnonymous_typeinfer_rc_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_typeinfer_rc_U1Size (union_anonymous_typeinfer_rc_u1_app app_v)) (8)).
    change (store_align_n 8 |-- store_align_n 8).
    entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_align.
    sep_apply UnionPaddingAnonymous_typeinfer_rc_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_typeinfer_rc_U1Size (union_anonymous_typeinfer_rc_u1_var var_v)) (4)).
    change (store_align_n 8 |-- store_align_n 8).
    entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_align.
    sep_apply UnionPaddingAnonymous_typeinfer_rc_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_typeinfer_rc_U1Size (union_anonymous_typeinfer_rc_u1_atom atom_v)) (4)).
    change (store_align_n 8 |-- store_align_n 8).
    entailer!.
Qed.

Lemma store_PredAnonymous_typeinfer_rc_U1_to_align : forall x v,
  UnionPredAnonymous_typeinfer_rc_U1 x v |-- store_align_n 8.
Proof.
  intros.
  sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef. sep_apply undefstore_PredAnonymous_typeinfer_rc_U1_to_align. entailer!.
Qed.

End Anonymous_typeinfer_rc_U1Predicates.

Module StoreUnionAnonymous_typeinfer_rc_U1AsElement.
  Definition A := RecordAnonymous_typeinfer_rc_U1.
  Definition sizeA := 8.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_typeinfer_rc_U1 -> Assertion :=
    UnionPredAnonymous_typeinfer_rc_U1.
  Definition undef_cell : addr -> Assertion :=
    UndefUnionPredAnonymous_typeinfer_rc_U1.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_typeinfer_rc_U1_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_typeinfer_rc_U1_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreUnionAnonymous_typeinfer_rc_U1AsElement.

Lemma StoreUnionAnonymous_typeinfer_rc_U1AsElement_sizeA_eq : StoreUnionAnonymous_typeinfer_rc_U1AsElement.sizeA = 8.
Proof.
  unfold StoreUnionAnonymous_typeinfer_rc_U1AsElement.sizeA.
try rewrite StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq; try rewrite sizeof_int;   lia.
Qed.

Module UnionAnonymous_typeinfer_rc_U1Array.
  Import StoreUnionAnonymous_typeinfer_rc_U1AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- UnionPredAnonymous_typeinfer_rc_U1 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefUnionPredAnonymous_typeinfer_rc_U1 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- UnionPredAnonymous_typeinfer_rc_U1 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefUnionPredAnonymous_typeinfer_rc_U1 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefUnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefUnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, UnionPredAnonymous_typeinfer_rc_U1 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- UnionPredAnonymous_typeinfer_rc_U1 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefUnionPredAnonymous_typeinfer_rc_U1 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, UnionPredAnonymous_typeinfer_rc_U1 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefUnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** UnionPredAnonymous_typeinfer_rc_U1 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreUnionAnonymous_typeinfer_rc_U1AsElement.cell StoreUnionAnonymous_typeinfer_rc_U1AsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End UnionAnonymous_typeinfer_rc_U1Array.

Section Anonymous_typeinfer_rc_U1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_typeinfer_rc_U1_to_uchar_full : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- UCharArray.undef_full x 8.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  destruct active as [arrow_v | app_v | var_v | atom_v].
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 0 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 8)) with (x + 8) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 0 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 8)) with (x + 8) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 4)) with (x + 4) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
  - unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 4)) with (x + 4) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_U1 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 8 |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros x Hx. unfold UndefUnionPredAnonymous_typeinfer_rc_U1.
  Exists (union_anonymous_typeinfer_rc_u1_arrow (zero_record_anonymous_typeinfer_rc_s1)).
  unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 0 nil))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 8 (cons 0 nil))). repeat constructor; lia.
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 8)) with (x + 8) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    entailer!.
Qed.

End Anonymous_typeinfer_rc_U1ByteProofs.

Section atypePredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutatype recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingatype (x : Z) : Assertion :=
  emp.

Lemma StructPaddingatype_to_align : forall x,
  StructPaddingatype x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingatype.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredatype (x : Z) (v : Recordatype) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "refcnt"))) # Int  |-> v.(atype_refcnt)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "t"))) # Int  |-> v.(atype_t)) **
  (UnionPredAnonymous_typeinfer_rc_U1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "d"))) v.(atype_d)) **
  (StructPaddingatype x).

Definition UndefStructPredatype (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "refcnt"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "t"))) # Int  |->_) **
  (UndefUnionPredAnonymous_typeinfer_rc_U1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "atype")) "d")))) **
  (StructPaddingatype x).

Lemma store_Predatype_to_undef : forall x v,
  StructPredatype x v |-- UndefStructPredatype x.
Proof.
  intros.
  unfold StructPredatype, UndefStructPredatype.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef.
  cancel.
Qed.

Lemma undefstore_Predatype_to_align : forall x,
  UndefStructPredatype x |-- store_align_n 16.
Proof.
  intros.
  unfold UndefStructPredatype.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_U1_to_align.
  unfold StructPaddingatype.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (8) (cons (4 * 1) (cons (4 * 1) (nil)))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreUnionAnonymous_typeinfer_rc_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq; try rewrite sizeof_int;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (8) (cons (4 * 1) (cons (4 * 1) (nil)))) with 16 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreUnionAnonymous_typeinfer_rc_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq; try rewrite sizeof_int; lia).
      entailer!.
Qed.

Lemma store_Predatype_to_align : forall x v,
  StructPredatype x v |-- store_align_n 16.
Proof.
  intros.
  sep_apply store_Predatype_to_undef.
  sep_apply undefstore_Predatype_to_align.
  cancel.
Qed.

End atypePredicates.

Module StoreStructatypeAsElement.
  Definition A := Recordatype.
  Definition sizeA := 16.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutatype recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordatype -> Assertion :=
    StructPredatype.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredatype.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predatype_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predatype_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predatype_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructatypeAsElement.

Lemma StoreStructatypeAsElement_sizeA_eq : StoreStructatypeAsElement.sizeA = 16.
Proof.
  unfold StoreStructatypeAsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreUnionAnonymous_typeinfer_rc_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq; try rewrite sizeof_int;   lia.
Qed.

Module StructatypeArray.
  Import StoreStructatypeAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutatype recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructatypeAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructatypeAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructatypeAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructatypeAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructatypeAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructatypeAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructatypeAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructatypeAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructatypeAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructatypeAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructatypeAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructatypeAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructatypeAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructatypeAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredatype (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredatype (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredatype base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredatype base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredatype (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredatype (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredatype (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredatype (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredatype (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredatype (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredatype (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredatype (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredatype (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredatype (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredatype x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredatype x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredatype x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredatype (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredatype (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredatype (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredatype (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredatype (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredatype (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredatype (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredatype (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredatype (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredatype (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructatypeAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructatypeAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructatypeAsElement.cell StoreStructatypeAsElement.undef_cell cell_laws). Qed.
  End GenericArray.
Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).
End StructatypeArray.

Section atypeByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutatype recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predatype_to_uchar_full : forall x,
  UndefStructPredatype x |-- UCharArray.undef_full x 16.
Proof.
  intros. unfold UndefStructPredatype, StructPaddingatype.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_U1_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_int; try rewrite StoreUnionAnonymous_typeinfer_rc_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_typeinfer_rc_S1AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S2AsElement_sizeA_eq; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_typeinfer_rc_S3AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite StoreStructAnonymous_typeinfer_rc_S4AsElement_sizeA_eq; try rewrite sizeof_int; 
  try rewrite record_eval_addr_expr_struct_atype_refcnt; try rewrite record_eval_addr_expr_struct_atype_t; try rewrite record_eval_addr_expr_struct_atype_d; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 8 (nil))))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_Predatype : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 16 |-- UndefStructPredatype x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 8 (nil))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 8 (nil))))). repeat constructor; lia.
  - unfold UndefStructPredatype, StructPaddingatype. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_atype_refcnt; try rewrite record_eval_addr_expr_struct_atype_t; try rewrite record_eval_addr_expr_struct_atype_d; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_int (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_U1 (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End atypeByteProofs.

Section Anonymous_typeinfer_rc_U1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_typeinfer_rc_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_ARROW : forall x active,
  ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _ARROW_padding : RecordAnonymous_typeinfer_rc_S1, (UndefStructPredAnonymous_typeinfer_rc_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow _ARROW_padding).
Proof.
  intros. destruct active as [arrow_v | app_v | var_v | atom_v].
  - Exists arrow_v.
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s1).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s1).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s1).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
Qed.

Lemma UndefAnonymous_typeinfer_rc_U1_to_undef_ARROW : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- EX _ARROW_padding : RecordAnonymous_typeinfer_rc_S1, (UndefStructPredAnonymous_typeinfer_rc_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow _ARROW_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  sep_apply ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_ARROW. entailer!.
Qed.

Lemma PredAnonymous_typeinfer_rc_U1_to_undef_ARROW : forall x active,
  UnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _ARROW_padding : RecordAnonymous_typeinfer_rc_S1, (UndefStructPredAnonymous_typeinfer_rc_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ARROW")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow _ARROW_padding).
Proof.
  intros. sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef. sep_apply UndefAnonymous_typeinfer_rc_U1_to_undef_ARROW. entailer!.
Qed.

Lemma undef_ARROW_to_UndefAnonymous_typeinfer_rc_U1 : forall x _ARROW_padding,
(UndefStructPredAnonymous_typeinfer_rc_S1 (x + 0)) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_arrow _ARROW_padding) |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Exists (union_anonymous_typeinfer_rc_u1_arrow _ARROW_padding).
  unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
  entailer!.
Qed.

Lemma ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_APP : forall x active,
  ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _APP_padding : RecordAnonymous_typeinfer_rc_S2, (UndefStructPredAnonymous_typeinfer_rc_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app _APP_padding).
Proof.
  intros. destruct active as [arrow_v | app_v | var_v | atom_v].
  - Exists (zero_record_anonymous_typeinfer_rc_s2).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S2 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists app_v.
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s2).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S2 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s2).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S2 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
Qed.

Lemma UndefAnonymous_typeinfer_rc_U1_to_undef_APP : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- EX _APP_padding : RecordAnonymous_typeinfer_rc_S2, (UndefStructPredAnonymous_typeinfer_rc_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app _APP_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  sep_apply ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_APP. entailer!.
Qed.

Lemma PredAnonymous_typeinfer_rc_U1_to_undef_APP : forall x active,
  UnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _APP_padding : RecordAnonymous_typeinfer_rc_S2, (UndefStructPredAnonymous_typeinfer_rc_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "APP")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app _APP_padding).
Proof.
  intros. sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef. sep_apply UndefAnonymous_typeinfer_rc_U1_to_undef_APP. entailer!.
Qed.

Lemma undef_APP_to_UndefAnonymous_typeinfer_rc_U1 : forall x _APP_padding,
(UndefStructPredAnonymous_typeinfer_rc_S2 (x + 0)) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_app _APP_padding) |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Exists (union_anonymous_typeinfer_rc_u1_app _APP_padding).
  unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
  entailer!.
Qed.

Lemma ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_VAR : forall x active,
  ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _VAR_padding : RecordAnonymous_typeinfer_rc_S3, (UndefStructPredAnonymous_typeinfer_rc_S3 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var _VAR_padding).
Proof.
  intros. destruct active as [arrow_v | app_v | var_v | atom_v].
  - Exists (zero_record_anonymous_typeinfer_rc_s3).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S3 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s3).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S3 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists var_v.
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s3).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S4_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S3 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
Qed.

Lemma UndefAnonymous_typeinfer_rc_U1_to_undef_VAR : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- EX _VAR_padding : RecordAnonymous_typeinfer_rc_S3, (UndefStructPredAnonymous_typeinfer_rc_S3 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var _VAR_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  sep_apply ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_VAR. entailer!.
Qed.

Lemma PredAnonymous_typeinfer_rc_U1_to_undef_VAR : forall x active,
  UnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _VAR_padding : RecordAnonymous_typeinfer_rc_S3, (UndefStructPredAnonymous_typeinfer_rc_S3 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "VAR")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var _VAR_padding).
Proof.
  intros. sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef. sep_apply UndefAnonymous_typeinfer_rc_U1_to_undef_VAR. entailer!.
Qed.

Lemma undef_VAR_to_UndefAnonymous_typeinfer_rc_U1 : forall x _VAR_padding,
(UndefStructPredAnonymous_typeinfer_rc_S3 (x + 0)) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_var _VAR_padding) |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Exists (union_anonymous_typeinfer_rc_u1_var _VAR_padding).
  unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
  entailer!.
Qed.

Lemma ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_ATOM : forall x active,
  ActiveUndefUnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _ATOM_padding : RecordAnonymous_typeinfer_rc_S4, (UndefStructPredAnonymous_typeinfer_rc_S4 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom _ATOM_padding).
Proof.
  intros. destruct active as [arrow_v | app_v | var_v | atom_v].
  - Exists (zero_record_anonymous_typeinfer_rc_s4).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S1_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S4 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s4).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S2_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S4 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_typeinfer_rc_s4).
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_typeinfer_rc_S3_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 8 ltac:(lia)).
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 8 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_typeinfer_rc_S4 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists atom_v.
    unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1, UnionPaddingAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
Qed.

Lemma UndefAnonymous_typeinfer_rc_U1_to_undef_ATOM : forall x,
  UndefUnionPredAnonymous_typeinfer_rc_U1 x |-- EX _ATOM_padding : RecordAnonymous_typeinfer_rc_S4, (UndefStructPredAnonymous_typeinfer_rc_S4 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom _ATOM_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Intros active.
  sep_apply ActiveUndefAnonymous_typeinfer_rc_U1_to_undef_ATOM. entailer!.
Qed.

Lemma PredAnonymous_typeinfer_rc_U1_to_undef_ATOM : forall x active,
  UnionPredAnonymous_typeinfer_rc_U1 x active |-- EX _ATOM_padding : RecordAnonymous_typeinfer_rc_S4, (UndefStructPredAnonymous_typeinfer_rc_S4 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous typeinfer_rc union 1")) "ATOM")))) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom _ATOM_padding).
Proof.
  intros. sep_apply store_PredAnonymous_typeinfer_rc_U1_to_undef. sep_apply UndefAnonymous_typeinfer_rc_U1_to_undef_ATOM. entailer!.
Qed.

Lemma undef_ATOM_to_UndefAnonymous_typeinfer_rc_U1 : forall x _ATOM_padding,
(UndefStructPredAnonymous_typeinfer_rc_S4 (x + 0)) ** UnionPaddingAnonymous_typeinfer_rc_U1 x (union_anonymous_typeinfer_rc_u1_atom _ATOM_padding) |-- UndefUnionPredAnonymous_typeinfer_rc_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_typeinfer_rc_U1. Exists (union_anonymous_typeinfer_rc_u1_atom _ATOM_padding).
  unfold ActiveUndefUnionPredAnonymous_typeinfer_rc_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ARROW; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_APP; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_VAR; try rewrite record_eval_addr_expr_union_anonymous_typeinfer_rc_union_1_ATOM; try lia.
  entailer!.
Qed.

End Anonymous_typeinfer_rc_U1ByteProofs.

Ltac record_strategy_bridge :=
  first [
  ].

Ltac record_strategy_bridge_fold :=
  first [
  ].

End RecordPredicates.
