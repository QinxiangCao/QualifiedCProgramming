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
    if String.eqb name "SmtProplist" then Some 8
    else if String.eqb name "SmtProp" then Some 16
    else if String.eqb name "anonymous smt_lang struct 2" then Some 8
    else if String.eqb name "anonymous smt_lang struct 1" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    if String.eqb name "anonymous smt_lang union 1" then Some 12
    else None.

  Definition sizeof_enum_type (name : string) : option Z :=
    if String.eqb name "SmtPropType" then Some 4
    else if String.eqb name "SmtPropUop" then Some 4
    else if String.eqb name "SmtPropBop" then Some 4
    else None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "SmtProplist" then Some 8
    else if String.eqb name "SmtProp" then Some 16
    else if String.eqb name "SmtPropType" then Some 4
    else if String.eqb name "SmtPropUop" then Some 4
    else if String.eqb name "SmtPropBop" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some (COT_base (FET_alias "SmtPropType"))
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some (COT_base (FET_union "anonymous smt_lang union 1"))
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropUop"))
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropBop"))
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 1"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 2"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some (COT_base FET_int)
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some (COT_base (FET_alias "SmtPropType"))
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some (COT_base (FET_union "anonymous smt_lang union 1"))
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropUop"))
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropBop"))
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 1"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 2"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some (COT_base FET_int)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some 0
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some 8
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some 0
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some 8
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some 0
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

Lemma sizeof_struct_SmtProplist_4 :
  sizeof_front_end_type (FET_struct "SmtProplist") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_SmtProp_3 :
  sizeof_front_end_type (FET_struct "SmtProp") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_smt_lang_struct_2_2 :
  sizeof_front_end_type (FET_struct "anonymous smt_lang struct 2") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_smt_lang_struct_1_1 :
  sizeof_front_end_type (FET_struct "anonymous smt_lang struct 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_smt_lang_union_1_1 :
  sizeof_front_end_type (FET_union "anonymous smt_lang union 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropType_3 :
  sizeof_front_end_type (FET_enum "SmtPropType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropUop_2 :
  sizeof_front_end_type (FET_enum "SmtPropUop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropBop_1 :
  sizeof_front_end_type (FET_enum "SmtPropBop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtProplist_5 :
  sizeof_front_end_type (FET_alias "SmtProplist") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtProp_4 :
  sizeof_front_end_type (FET_alias "SmtProp") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropType_3 :
  sizeof_front_end_type (FET_alias "SmtPropType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropUop_2 :
  sizeof_front_end_type (FET_alias "SmtPropUop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropBop_1 :
  sizeof_front_end_type (FET_alias "SmtPropBop") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_SmtProplist_prop_1 : forall base,
  field_address base (COT_base (FET_struct "SmtProplist")) "prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProplist_prop_1 :
  CNotation.field_type (COT_base (FET_struct "SmtProplist")) "prop" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProplist_prop_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProplist")) "prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProplist_next_2 : forall base,
  field_address base (COT_base (FET_struct "SmtProplist")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProplist_next_2 :
  CNotation.field_type (COT_base (FET_struct "SmtProplist")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProplist_next_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProplist")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProp_type_1 : forall base,
  field_address base (COT_base (FET_struct "SmtProp")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProp_type_1 :
  CNotation.field_type (COT_base (FET_struct "SmtProp")) "type" = COT_base (FET_alias "SmtPropType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProp_type_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProp")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProp_prop_2 : forall base,
  field_address base (COT_base (FET_struct "SmtProp")) "prop" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProp_prop_2 :
  CNotation.field_type (COT_base (FET_struct "SmtProp")) "prop" = COT_base (FET_union "anonymous smt_lang union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProp_prop_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProp")) "prop")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_2_op_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_2_op_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = COT_base (FET_alias "SmtPropUop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_2_op_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 2")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_2_prop1_2 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_2_prop1_2 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_2_prop1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 2")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_op_1 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_op_1 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = COT_base (FET_alias "SmtPropBop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_op_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_prop1_2 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_prop1_2 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_prop2_3 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_prop2_3 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "prop2")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Binary_prop_1 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Binary_prop_1 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = COT_base (FET_struct "anonymous smt_lang struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Binary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Unary_prop_2 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Unary_prop_2 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = COT_base (FET_struct "anonymous smt_lang struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Unary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Propvar_3 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Propvar_3 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Propvar")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProplist_prop_5_1 : forall base,
  field_address base (COT_base (FET_alias "SmtProplist")) "prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProplist_prop_5_1 :
  CNotation.field_type (COT_base (FET_alias "SmtProplist")) "prop" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProplist_prop_5_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProplist")) "prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProplist_next_5_2 : forall base,
  field_address base (COT_base (FET_alias "SmtProplist")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProplist_next_5_2 :
  CNotation.field_type (COT_base (FET_alias "SmtProplist")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProplist_next_5_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProplist")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProp_type_4_1 : forall base,
  field_address base (COT_base (FET_alias "SmtProp")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProp_type_4_1 :
  CNotation.field_type (COT_base (FET_alias "SmtProp")) "type" = COT_base (FET_alias "SmtPropType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProp_type_4_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProp")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProp_prop_4_2 : forall base,
  field_address base (COT_base (FET_alias "SmtProp")) "prop" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProp_prop_4_2 :
  CNotation.field_type (COT_base (FET_alias "SmtProp")) "prop" = COT_base (FET_union "anonymous smt_lang union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProp_prop_4_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProp")) "prop")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_2_op_2_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 2")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_2_op_2_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 2")) "op" = COT_base (FET_alias "SmtPropUop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_2_op_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 2")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_2_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 2")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_2_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 2")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 2")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_op_1_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_op_1_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "op" = COT_base (FET_alias "SmtPropBop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_op_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_1_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_1_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_1_3 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop2" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_1_3 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop2" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "prop2")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_1_1 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Binary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_1_1 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Binary_prop" = COT_base (FET_struct "anonymous smt_lang struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Binary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_1_2 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Unary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_1_2 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Unary_prop" = COT_base (FET_struct "anonymous smt_lang struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Unary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Propvar_1_3 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Propvar" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Propvar_1_3 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Propvar" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Propvar_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Propvar")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutSmtProplist `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutSmtProplist_sizeof : sizeof_front_end_type_opt (FET_struct "SmtProplist") = Some 8;
  RecordLayoutSmtProplist_type_prop : field_type_opt (COT_base (FET_struct "SmtProplist")) "prop" = Some (COT_base FET_ptr);
  RecordLayoutSmtProplist_address_prop : forall x, field_address_opt x (COT_base (FET_struct "SmtProplist")) "prop" = Some (x + 0);
  RecordLayoutSmtProplist_type_next : field_type_opt (COT_base (FET_struct "SmtProplist")) "next" = Some (COT_base FET_ptr);
  RecordLayoutSmtProplist_address_next : forall x, field_address_opt x (COT_base (FET_struct "SmtProplist")) "next" = Some (x + 4)
}.

Section RecordLayoutSmtProplistFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutSmtProplist recordCEnv arch}.
Lemma record_eval_addr_expr_struct_SmtProplist_prop (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SmtProplist")) "prop")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "SmtProplist")) "prop" = x + 0).
  unfold field_address. rewrite (@RecordLayoutSmtProplist_address_prop recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_SmtProplist_next (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SmtProplist")) "next")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "SmtProplist")) "next" = x + 4).
  unfold field_address. rewrite (@RecordLayoutSmtProplist_address_next recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutSmtProplistFacts.

Record RecordSmtProplist : Type := make_record_smtproplist {
  SmtProplist_prop : Z;
  SmtProplist_next : Z
}.

Definition zero_record_smtproplist : RecordSmtProplist :=
  make_record_smtproplist 0 0.

#[export] Instance program_RecordLayoutSmtProplist : @RecordLayoutSmtProplist ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_smt_lang_S1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_smt_lang_S1_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous smt_lang struct 1") = Some 12;
  RecordLayoutAnonymous_smt_lang_S1_type_op : field_type_opt (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = Some (COT_base (FET_alias "SmtPropBop"));
  RecordLayoutAnonymous_smt_lang_S1_address_op : forall x, field_address_opt x (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = Some (x + 0);
  RecordLayoutAnonymous_smt_lang_S1_type_prop1 : field_type_opt (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_smt_lang_S1_address_prop1 : forall x, field_address_opt x (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = Some (x + 4);
  RecordLayoutAnonymous_smt_lang_S1_type_prop2 : field_type_opt (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_smt_lang_S1_address_prop2 : forall x, field_address_opt x (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = Some (x + 8)
}.

Section RecordLayoutAnonymous_smt_lang_S1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_smt_lang_S1 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_op (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous smt_lang struct 1")) "op")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_S1_address_op recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop1 (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous smt_lang struct 1")) "prop1")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_S1_address_prop1 recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop2 (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous smt_lang struct 1")) "prop2")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = x + 8).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_S1_address_prop2 recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_smt_lang_S1Facts.

Record RecordAnonymous_smt_lang_S1 : Type := make_record_anonymous_smt_lang_s1 {
  Anonymous_smt_lang_S1_op : Z;
  Anonymous_smt_lang_S1_prop1 : Z;
  Anonymous_smt_lang_S1_prop2 : Z
}.

Definition zero_record_anonymous_smt_lang_s1 : RecordAnonymous_smt_lang_S1 :=
  make_record_anonymous_smt_lang_s1 0 0 0.

#[export] Instance program_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_smt_lang_S2 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_smt_lang_S2_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous smt_lang struct 2") = Some 8;
  RecordLayoutAnonymous_smt_lang_S2_type_op : field_type_opt (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = Some (COT_base (FET_alias "SmtPropUop"));
  RecordLayoutAnonymous_smt_lang_S2_address_op : forall x, field_address_opt x (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = Some (x + 0);
  RecordLayoutAnonymous_smt_lang_S2_type_prop1 : field_type_opt (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_smt_lang_S2_address_prop1 : forall x, field_address_opt x (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = Some (x + 4)
}.

Section RecordLayoutAnonymous_smt_lang_S2Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_smt_lang_S2 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_op (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous smt_lang struct 2")) "op")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_S2_address_op recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_prop1 (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous smt_lang struct 2")) "prop1")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_S2_address_prop1 recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_smt_lang_S2Facts.

Record RecordAnonymous_smt_lang_S2 : Type := make_record_anonymous_smt_lang_s2 {
  Anonymous_smt_lang_S2_op : Z;
  Anonymous_smt_lang_S2_prop1 : Z
}.

Definition zero_record_anonymous_smt_lang_s2 : RecordAnonymous_smt_lang_S2 :=
  make_record_anonymous_smt_lang_s2 0 0.

#[export] Instance program_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_smt_lang_U1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_smt_lang_U1_sizeof : sizeof_front_end_type_opt (FET_union "anonymous smt_lang union 1") = Some 12;
  RecordLayoutAnonymous_smt_lang_U1_type_Binary_prop : field_type_opt (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = Some (COT_base (FET_struct "anonymous smt_lang struct 1"));
  RecordLayoutAnonymous_smt_lang_U1_address_Binary_prop : forall x, field_address_opt x (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = Some (x + 0);
  RecordLayoutAnonymous_smt_lang_U1_type_Unary_prop : field_type_opt (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = Some (COT_base (FET_struct "anonymous smt_lang struct 2"));
  RecordLayoutAnonymous_smt_lang_U1_address_Unary_prop : forall x, field_address_opt x (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = Some (x + 0);
  RecordLayoutAnonymous_smt_lang_U1_type_Propvar : field_type_opt (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = Some (COT_base FET_int);
  RecordLayoutAnonymous_smt_lang_U1_address_Propvar : forall x, field_address_opt x (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = Some (x + 0);
  RecordLayoutAnonymous_smt_lang_U1_dep_RecordLayoutAnonymous_smt_lang_S1 : RecordLayoutAnonymous_smt_lang_S1;
  RecordLayoutAnonymous_smt_lang_U1_dep_RecordLayoutAnonymous_smt_lang_S2 : RecordLayoutAnonymous_smt_lang_S2
}.

#[export] Existing Instance RecordLayoutAnonymous_smt_lang_U1_dep_RecordLayoutAnonymous_smt_lang_S1.
#[export] Existing Instance RecordLayoutAnonymous_smt_lang_U1_dep_RecordLayoutAnonymous_smt_lang_S2.
Section RecordLayoutAnonymous_smt_lang_U1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv arch}.
Lemma record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous smt_lang union 1")) "Binary_prop")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_U1_address_Binary_prop recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous smt_lang union 1")) "Unary_prop")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_U1_address_Unary_prop recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous smt_lang union 1")) "Propvar")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_smt_lang_U1_address_Propvar recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_smt_lang_U1Facts.

Inductive RecordAnonymous_smt_lang_U1 : Type :=
  | union_anonymous_smt_lang_u1_binary_prop : RecordAnonymous_smt_lang_S1 -> RecordAnonymous_smt_lang_U1
  | union_anonymous_smt_lang_u1_unary_prop : RecordAnonymous_smt_lang_S2 -> RecordAnonymous_smt_lang_U1
  | union_anonymous_smt_lang_u1_propvar : Z -> RecordAnonymous_smt_lang_U1.

Definition zero_record_anonymous_smt_lang_u1 : RecordAnonymous_smt_lang_U1 :=
  union_anonymous_smt_lang_u1_binary_prop (zero_record_anonymous_smt_lang_s1).

#[export] Instance program_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

Class RecordLayoutSmtProp `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutSmtProp_sizeof : sizeof_front_end_type_opt (FET_struct "SmtProp") = Some 16;
  RecordLayoutSmtProp_type_type : field_type_opt (COT_base (FET_struct "SmtProp")) "type" = Some (COT_base (FET_alias "SmtPropType"));
  RecordLayoutSmtProp_address_type : forall x, field_address_opt x (COT_base (FET_struct "SmtProp")) "type" = Some (x + 0);
  RecordLayoutSmtProp_type_prop : field_type_opt (COT_base (FET_struct "SmtProp")) "prop" = Some (COT_base (FET_union "anonymous smt_lang union 1"));
  RecordLayoutSmtProp_address_prop : forall x, field_address_opt x (COT_base (FET_struct "SmtProp")) "prop" = Some (x + 4);
  RecordLayoutSmtProp_dep_RecordLayoutAnonymous_smt_lang_U1 : RecordLayoutAnonymous_smt_lang_U1
}.

#[export] Existing Instance RecordLayoutSmtProp_dep_RecordLayoutAnonymous_smt_lang_U1.
Section RecordLayoutSmtPropFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutSmtProp recordCEnv arch}.
Lemma record_eval_addr_expr_struct_SmtProp_type (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SmtProp")) "type")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "SmtProp")) "type" = x + 0).
  unfold field_address. rewrite (@RecordLayoutSmtProp_address_type recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_SmtProp_prop (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "SmtProp")) "prop")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "SmtProp")) "prop" = x + 4).
  unfold field_address. rewrite (@RecordLayoutSmtProp_address_prop recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutSmtPropFacts.

Record RecordSmtProp : Type := make_record_smtprop {
  SmtProp_type : Z;
  SmtProp_prop : RecordAnonymous_smt_lang_U1
}.

Definition zero_record_smtprop : RecordSmtProp :=
  make_record_smtprop 0 (zero_record_anonymous_smt_lang_u1).

#[export] Instance program_RecordLayoutSmtProp : @RecordLayoutSmtProp ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance : Inhabited RecordSmtProplist :=
  {| inhabitant := zero_record_smtproplist |}.

#[export] Instance : Inhabited RecordSmtProp :=
  {| inhabitant := zero_record_smtprop |}.

#[export] Instance : Inhabited RecordAnonymous_smt_lang_S2 :=
  {| inhabitant := zero_record_anonymous_smt_lang_s2 |}.

#[export] Instance : Inhabited RecordAnonymous_smt_lang_S1 :=
  {| inhabitant := zero_record_anonymous_smt_lang_s1 |}.

#[export] Instance : Inhabited RecordAnonymous_smt_lang_U1 :=
  {| inhabitant := zero_record_anonymous_smt_lang_u1 |}.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Section SmtProplistPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutSmtProplist recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingSmtProplist (x : Z) : Assertion :=
  emp.

Lemma StructPaddingSmtProplist_to_align : forall x,
  StructPaddingSmtProplist x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingSmtProplist.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredSmtProplist (x : Z) (v : RecordSmtProplist) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProplist")) "prop"))) # Ptr  |-> v.(SmtProplist_prop)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProplist")) "next"))) # Ptr  |-> v.(SmtProplist_next)) **
  (StructPaddingSmtProplist x).

Definition UndefStructPredSmtProplist (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProplist")) "prop"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProplist")) "next"))) # Ptr  |->_) **
  (StructPaddingSmtProplist x).

Lemma store_PredSmtProplist_to_undef : forall x v,
  StructPredSmtProplist x v |-- UndefStructPredSmtProplist x.
Proof.
  intros.
  unfold StructPredSmtProplist, UndefStructPredSmtProplist.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_PredSmtProplist_to_align : forall x,
  UndefStructPredSmtProplist x |-- store_align_n 8.
Proof.
  intros.
  unfold UndefStructPredSmtProplist.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingSmtProplist.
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

Lemma store_PredSmtProplist_to_align : forall x v,
  StructPredSmtProplist x v |-- store_align_n 8.
Proof.
  intros.
  sep_apply store_PredSmtProplist_to_undef.
  sep_apply undefstore_PredSmtProplist_to_align.
  cancel.
Qed.

End SmtProplistPredicates.

Module StoreStructSmtProplistAsElement.
  Definition A := RecordSmtProplist.
  Definition sizeA := 8.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutSmtProplist recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordSmtProplist -> Assertion :=
    StructPredSmtProplist.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredSmtProplist.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredSmtProplist_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredSmtProplist_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredSmtProplist_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructSmtProplistAsElement.

Lemma StoreStructSmtProplistAsElement_sizeA_eq : StoreStructSmtProplistAsElement.sizeA = 8.
Proof.
  unfold StoreStructSmtProplistAsElement.sizeA.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructSmtProplistArray.
  Import StoreStructSmtProplistAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutSmtProplist recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructSmtProplistAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructSmtProplistAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructSmtProplistAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructSmtProplistAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructSmtProplistAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructSmtProplistAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructSmtProplistAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructSmtProplistAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructSmtProplistAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructSmtProplistAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructSmtProplistAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructSmtProplistAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructSmtProplistAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredSmtProplist (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredSmtProplist (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredSmtProplist base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredSmtProplist base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredSmtProplist (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredSmtProplist (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredSmtProplist (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredSmtProplist (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredSmtProplist (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredSmtProplist (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredSmtProplist (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredSmtProplist (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredSmtProplist (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredSmtProplist (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredSmtProplist x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredSmtProplist x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredSmtProplist x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredSmtProplist (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredSmtProplist (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredSmtProplist (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredSmtProplist (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredSmtProplist (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredSmtProplist (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredSmtProplist (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredSmtProplist (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredSmtProplist (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredSmtProplist (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructSmtProplistAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructSmtProplistAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructSmtProplistAsElement.cell StoreStructSmtProplistAsElement.undef_cell cell_laws). Qed.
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
End StructSmtProplistArray.

Section SmtProplistByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutSmtProplist recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredSmtProplist_to_uchar_full : forall x,
  UndefStructPredSmtProplist x |-- UCharArray.undef_full x 8.
Proof.
  intros. unfold UndefStructPredSmtProplist, StructPaddingSmtProplist.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_SmtProplist_prop; try rewrite record_eval_addr_expr_struct_SmtProplist_next; try lia.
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

Lemma uchar_full_to_undefstore_PredSmtProplist : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 8 |-- UndefStructPredSmtProplist x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (nil)))). repeat constructor; lia.
  - unfold UndefStructPredSmtProplist, StructPaddingSmtProplist. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_SmtProplist_prop; try rewrite record_eval_addr_expr_struct_SmtProplist_next; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_ptr (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End SmtProplistByteProofs.

Section Anonymous_smt_lang_S1Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_smt_lang_S1 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_smt_lang_S1_to_align : forall x,
  StructPaddingAnonymous_smt_lang_S1 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_smt_lang_S1.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_smt_lang_S1 (x : Z) (v : RecordAnonymous_smt_lang_S1) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "op"))) # Int  |-> v.(Anonymous_smt_lang_S1_op)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "prop1"))) # Ptr  |-> v.(Anonymous_smt_lang_S1_prop1)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "prop2"))) # Ptr  |-> v.(Anonymous_smt_lang_S1_prop2)) **
  (StructPaddingAnonymous_smt_lang_S1 x).

Definition UndefStructPredAnonymous_smt_lang_S1 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "op"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "prop1"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 1")) "prop2"))) # Ptr  |->_) **
  (StructPaddingAnonymous_smt_lang_S1 x).

Lemma store_PredAnonymous_smt_lang_S1_to_undef : forall x v,
  StructPredAnonymous_smt_lang_S1 x v |-- UndefStructPredAnonymous_smt_lang_S1 x.
Proof.
  intros.
  unfold StructPredAnonymous_smt_lang_S1, UndefStructPredAnonymous_smt_lang_S1.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_smt_lang_S1_to_align : forall x,
  UndefStructPredAnonymous_smt_lang_S1 x |-- store_align_n 12.
Proof.
  intros.
  unfold UndefStructPredAnonymous_smt_lang_S1.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingAnonymous_smt_lang_S1.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (ptr_size_Z) (cons (4 * 1) (nil)))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (ptr_size_Z) (cons (4 * 1) (nil)))) with 12 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_smt_lang_S1_to_align : forall x v,
  StructPredAnonymous_smt_lang_S1 x v |-- store_align_n 12.
Proof.
  intros.
  sep_apply store_PredAnonymous_smt_lang_S1_to_undef.
  sep_apply undefstore_PredAnonymous_smt_lang_S1_to_align.
  cancel.
Qed.

End Anonymous_smt_lang_S1Predicates.

Module StoreStructAnonymous_smt_lang_S1AsElement.
  Definition A := RecordAnonymous_smt_lang_S1.
  Definition sizeA := 12.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S1 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_smt_lang_S1 -> Assertion :=
    StructPredAnonymous_smt_lang_S1.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_smt_lang_S1.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_smt_lang_S1_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_smt_lang_S1_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_smt_lang_S1_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_smt_lang_S1AsElement.

Lemma StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq : StoreStructAnonymous_smt_lang_S1AsElement.sizeA = 12.
Proof.
  unfold StoreStructAnonymous_smt_lang_S1AsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructAnonymous_smt_lang_S1Array.
  Import StoreStructAnonymous_smt_lang_S1AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S1 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_smt_lang_S1AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_smt_lang_S1AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_smt_lang_S1AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_smt_lang_S1 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_smt_lang_S1 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_smt_lang_S1 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_smt_lang_S1 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_smt_lang_S1 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_smt_lang_S1 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_smt_lang_S1 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_smt_lang_S1 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_smt_lang_S1 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_smt_lang_S1 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_smt_lang_S1 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_smt_lang_S1 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_smt_lang_S1 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_smt_lang_S1 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_smt_lang_S1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_smt_lang_S1 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_smt_lang_S1AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_smt_lang_S1AsElement.cell StoreStructAnonymous_smt_lang_S1AsElement.undef_cell cell_laws). Qed.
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
End StructAnonymous_smt_lang_S1Array.

Section Anonymous_smt_lang_S1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_smt_lang_S1_to_uchar_full : forall x,
  UndefStructPredAnonymous_smt_lang_S1 x |-- UCharArray.undef_full x 12.
Proof.
  intros. unfold UndefStructPredAnonymous_smt_lang_S1, StructPaddingAnonymous_smt_lang_S1.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_op; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop1; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop2; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (nil))))).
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

Lemma uchar_full_to_undefstore_PredAnonymous_smt_lang_S1 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 12 |-- UndefStructPredAnonymous_smt_lang_S1 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (nil))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (nil))))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_smt_lang_S1, StructPaddingAnonymous_smt_lang_S1. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_op; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop1; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop2; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_smt_lang_S1ByteProofs.

Section Anonymous_smt_lang_S2Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S2 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingAnonymous_smt_lang_S2 (x : Z) : Assertion :=
  emp.

Lemma StructPaddingAnonymous_smt_lang_S2_to_align : forall x,
  StructPaddingAnonymous_smt_lang_S2 x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingAnonymous_smt_lang_S2.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredAnonymous_smt_lang_S2 (x : Z) (v : RecordAnonymous_smt_lang_S2) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 2")) "op"))) # Int  |-> v.(Anonymous_smt_lang_S2_op)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 2")) "prop1"))) # Ptr  |-> v.(Anonymous_smt_lang_S2_prop1)) **
  (StructPaddingAnonymous_smt_lang_S2 x).

Definition UndefStructPredAnonymous_smt_lang_S2 (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 2")) "op"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "anonymous smt_lang struct 2")) "prop1"))) # Ptr  |->_) **
  (StructPaddingAnonymous_smt_lang_S2 x).

Lemma store_PredAnonymous_smt_lang_S2_to_undef : forall x v,
  StructPredAnonymous_smt_lang_S2 x v |-- UndefStructPredAnonymous_smt_lang_S2 x.
Proof.
  intros.
  unfold StructPredAnonymous_smt_lang_S2, UndefStructPredAnonymous_smt_lang_S2.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_PredAnonymous_smt_lang_S2_to_align : forall x,
  UndefStructPredAnonymous_smt_lang_S2 x |-- store_align_n 8.
Proof.
  intros.
  unfold UndefStructPredAnonymous_smt_lang_S2.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingAnonymous_smt_lang_S2.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (4 * 1) (nil))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (4 * 1) (nil))) with 8 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_PredAnonymous_smt_lang_S2_to_align : forall x v,
  StructPredAnonymous_smt_lang_S2 x v |-- store_align_n 8.
Proof.
  intros.
  sep_apply store_PredAnonymous_smt_lang_S2_to_undef.
  sep_apply undefstore_PredAnonymous_smt_lang_S2_to_align.
  cancel.
Qed.

End Anonymous_smt_lang_S2Predicates.

Module StoreStructAnonymous_smt_lang_S2AsElement.
  Definition A := RecordAnonymous_smt_lang_S2.
  Definition sizeA := 8.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S2 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_smt_lang_S2 -> Assertion :=
    StructPredAnonymous_smt_lang_S2.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredAnonymous_smt_lang_S2.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_smt_lang_S2_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_smt_lang_S2_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_smt_lang_S2_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructAnonymous_smt_lang_S2AsElement.

Lemma StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq : StoreStructAnonymous_smt_lang_S2AsElement.sizeA = 8.
Proof.
  unfold StoreStructAnonymous_smt_lang_S2AsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructAnonymous_smt_lang_S2Array.
  Import StoreStructAnonymous_smt_lang_S2AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S2 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructAnonymous_smt_lang_S2AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructAnonymous_smt_lang_S2AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructAnonymous_smt_lang_S2AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredAnonymous_smt_lang_S2 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredAnonymous_smt_lang_S2 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredAnonymous_smt_lang_S2 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredAnonymous_smt_lang_S2 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredAnonymous_smt_lang_S2 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredAnonymous_smt_lang_S2 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredAnonymous_smt_lang_S2 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredAnonymous_smt_lang_S2 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredAnonymous_smt_lang_S2 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredAnonymous_smt_lang_S2 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredAnonymous_smt_lang_S2 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredAnonymous_smt_lang_S2 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredAnonymous_smt_lang_S2 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredAnonymous_smt_lang_S2 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredAnonymous_smt_lang_S2 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredAnonymous_smt_lang_S2 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructAnonymous_smt_lang_S2AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructAnonymous_smt_lang_S2AsElement.cell StoreStructAnonymous_smt_lang_S2AsElement.undef_cell cell_laws). Qed.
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
End StructAnonymous_smt_lang_S2Array.

Section Anonymous_smt_lang_S2ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_S2 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_smt_lang_S2_to_uchar_full : forall x,
  UndefStructPredAnonymous_smt_lang_S2 x |-- UCharArray.undef_full x 8.
Proof.
  intros. unfold UndefStructPredAnonymous_smt_lang_S2, StructPaddingAnonymous_smt_lang_S2.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_op; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_prop1; try lia.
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

Lemma uchar_full_to_undefstore_PredAnonymous_smt_lang_S2 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 8 |-- UndefStructPredAnonymous_smt_lang_S2 x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (nil)))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (nil)))). repeat constructor; lia.
  - unfold UndefStructPredAnonymous_smt_lang_S2, StructPaddingAnonymous_smt_lang_S2. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_op; try rewrite record_eval_addr_expr_struct_anonymous_smt_lang_struct_2_prop1; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End Anonymous_smt_lang_S2ByteProofs.

Section Anonymous_smt_lang_U1Predicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition UnionPaddingAnonymous_smt_lang_U1Size (v : RecordAnonymous_smt_lang_U1) : Z :=
  match v with
  | union_anonymous_smt_lang_u1_binary_prop _ => 0
  | union_anonymous_smt_lang_u1_unary_prop _ => 4
  | union_anonymous_smt_lang_u1_propvar _ => 8
  end.

Definition UnionPaddingAnonymous_smt_lang_U1 (x : Z) (v : RecordAnonymous_smt_lang_U1) : Assertion :=
  andp (coq_prop (aligned 4 x)) (
  match v with
  | union_anonymous_smt_lang_u1_binary_prop _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop"))) + 12) 0
  | union_anonymous_smt_lang_u1_unary_prop _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop"))) + 8) 4
  | union_anonymous_smt_lang_u1_propvar _ => UCharArray.undef_full ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) + 4) 8
  end).

Lemma UnionPaddingAnonymous_smt_lang_U1_to_align : forall x v,
  UnionPaddingAnonymous_smt_lang_U1 x v |-- store_align_n (UnionPaddingAnonymous_smt_lang_U1Size v).
Proof.
  intros. destruct v as [binary_prop_v | unary_prop_v | propvar_v].
  - unfold UnionPaddingAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (0 * 1) with 0 by lia.
    entailer!.
  - unfold UnionPaddingAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (4 * 1) with 4 by lia.
    entailer!.
  - unfold UnionPaddingAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1Size. Intros.
    sep_apply UCharArray.undef_full_to_align.
    try rewrite sizeof_uchar.
    replace (8 * 1) with 8 by lia.
    entailer!.
Qed.

Definition UnionPredAnonymous_smt_lang_U1 (x : Z) (v : RecordAnonymous_smt_lang_U1) : Assertion :=
  match v with
  | union_anonymous_smt_lang_u1_binary_prop binary_prop_v =>
      (StructPredAnonymous_smt_lang_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop"))) binary_prop_v) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop binary_prop_v))
  | union_anonymous_smt_lang_u1_unary_prop unary_prop_v =>
      (StructPredAnonymous_smt_lang_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop"))) unary_prop_v) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop unary_prop_v))
  | union_anonymous_smt_lang_u1_propvar propvar_v =>
      ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) # Int |-> propvar_v) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar propvar_v))
  end.

Definition ActiveUndefUnionPredAnonymous_smt_lang_U1 (x : Z) (active : RecordAnonymous_smt_lang_U1) : Assertion :=
  match active with
  | union_anonymous_smt_lang_u1_binary_prop binary_prop_v =>
      (UndefStructPredAnonymous_smt_lang_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop")))) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop binary_prop_v))
  | union_anonymous_smt_lang_u1_unary_prop unary_prop_v =>
      (UndefStructPredAnonymous_smt_lang_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop")))) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop unary_prop_v))
  | union_anonymous_smt_lang_u1_propvar propvar_v =>
      ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) # Int |->_) **
        (UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar propvar_v))
  end.

Definition UndefUnionPredAnonymous_smt_lang_U1 (x : Z) : Assertion :=
  EX active : RecordAnonymous_smt_lang_U1, ActiveUndefUnionPredAnonymous_smt_lang_U1 x active.

Lemma store_PredAnonymous_smt_lang_U1_to_undef : forall x v,
  UnionPredAnonymous_smt_lang_U1 x v |-- UndefUnionPredAnonymous_smt_lang_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1.
  destruct v as [binary_prop_v | unary_prop_v | propvar_v].
  - Exists (union_anonymous_smt_lang_u1_binary_prop binary_prop_v).
    unfold UnionPredAnonymous_smt_lang_U1, ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1.
    Intros.
  sep_apply store_PredAnonymous_smt_lang_S1_to_undef.
    entailer!.
  - Exists (union_anonymous_smt_lang_u1_unary_prop unary_prop_v).
    unfold UnionPredAnonymous_smt_lang_U1, ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1.
    Intros.
  sep_apply store_PredAnonymous_smt_lang_S2_to_undef.
    entailer!.
  - Exists (union_anonymous_smt_lang_u1_propvar propvar_v).
    unfold UnionPredAnonymous_smt_lang_U1, ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1.
    Intros.
  sep_apply store_int_undef_store_int.
    entailer!.
Qed.

Lemma undefstore_PredAnonymous_smt_lang_U1_to_align : forall x,
  UndefUnionPredAnonymous_smt_lang_U1 x |-- store_align_n 12.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Intros active.
  destruct active as [binary_prop_v | unary_prop_v | propvar_v].
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. Intros.
  sep_apply undefstore_PredAnonymous_smt_lang_S1_to_align.
    sep_apply UnionPaddingAnonymous_smt_lang_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_smt_lang_U1Size (union_anonymous_smt_lang_u1_binary_prop binary_prop_v)) (12)).
    change (store_align_n 12 |-- store_align_n 12).
    entailer!.
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. Intros.
  sep_apply undefstore_PredAnonymous_smt_lang_S2_to_align.
    sep_apply UnionPaddingAnonymous_smt_lang_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_smt_lang_U1Size (union_anonymous_smt_lang_u1_unary_prop unary_prop_v)) (8)).
    change (store_align_n 12 |-- store_align_n 12).
    entailer!.
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. Intros.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
    sep_apply UnionPaddingAnonymous_smt_lang_U1_to_align.
    sep_apply (store_align_merge (UnionPaddingAnonymous_smt_lang_U1Size (union_anonymous_smt_lang_u1_propvar propvar_v)) (4 * 1)).
    change (store_align_n 12 |-- store_align_n 12).
    entailer!.
Qed.

Lemma store_PredAnonymous_smt_lang_U1_to_align : forall x v,
  UnionPredAnonymous_smt_lang_U1 x v |-- store_align_n 12.
Proof.
  intros.
  sep_apply store_PredAnonymous_smt_lang_U1_to_undef. sep_apply undefstore_PredAnonymous_smt_lang_U1_to_align. entailer!.
Qed.

End Anonymous_smt_lang_U1Predicates.

Module StoreUnionAnonymous_smt_lang_U1AsElement.
  Definition A := RecordAnonymous_smt_lang_U1.
  Definition sizeA := 12.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordAnonymous_smt_lang_U1 -> Assertion :=
    UnionPredAnonymous_smt_lang_U1.
  Definition undef_cell : addr -> Assertion :=
    UndefUnionPredAnonymous_smt_lang_U1.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredAnonymous_smt_lang_U1_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredAnonymous_smt_lang_U1_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredAnonymous_smt_lang_U1_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreUnionAnonymous_smt_lang_U1AsElement.

Lemma StoreUnionAnonymous_smt_lang_U1AsElement_sizeA_eq : StoreUnionAnonymous_smt_lang_U1AsElement.sizeA = 12.
Proof.
  unfold StoreUnionAnonymous_smt_lang_U1AsElement.sizeA.
try rewrite StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int;   lia.
Qed.

Module UnionAnonymous_smt_lang_U1Array.
  Import StoreUnionAnonymous_smt_lang_U1AsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreUnionAnonymous_smt_lang_U1AsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreUnionAnonymous_smt_lang_U1AsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- UnionPredAnonymous_smt_lang_U1 (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefUnionPredAnonymous_smt_lang_U1 (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- UnionPredAnonymous_smt_lang_U1 base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefUnionPredAnonymous_smt_lang_U1 base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefUnionPredAnonymous_smt_lang_U1 (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefUnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefUnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefUnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, UnionPredAnonymous_smt_lang_U1 (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- UnionPredAnonymous_smt_lang_U1 x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefUnionPredAnonymous_smt_lang_U1 x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, UnionPredAnonymous_smt_lang_U1 x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefUnionPredAnonymous_smt_lang_U1 (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** UnionPredAnonymous_smt_lang_U1 (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreUnionAnonymous_smt_lang_U1AsElement.cell StoreUnionAnonymous_smt_lang_U1AsElement.undef_cell cell_laws). Qed.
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
End UnionAnonymous_smt_lang_U1Array.

Section Anonymous_smt_lang_U1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredAnonymous_smt_lang_U1_to_uchar_full : forall x,
  UndefUnionPredAnonymous_smt_lang_U1 x |-- UCharArray.undef_full x 12.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Intros active.
  destruct active as [binary_prop_v | unary_prop_v | propvar_v].
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_smt_lang_S1_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 12 (cons 0 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 12)) with (x + 12) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply undefstore_PredAnonymous_smt_lang_S2_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 8 (cons 4 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 8)) with (x + 8) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
  - unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
  sep_apply union_undef_int_to_uchar_full.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 8 nil))).
    + cbn [union_uchar_chunks].
      try rewrite UCharArray.undef_full_empty.
      try replace (x + 0) with x by lia.
      try replace ((x + 4)) with (x + 4) by lia.
      cancel; entailer!.
    + eapply derivable1_trans.
      * apply union_uchar_chunks_to_full. repeat constructor; lia.
      * cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredAnonymous_smt_lang_U1 : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 12 |-- UndefUnionPredAnonymous_smt_lang_U1 x.
Proof.
  intros x Hx. unfold UndefUnionPredAnonymous_smt_lang_U1.
  Exists (union_anonymous_smt_lang_u1_binary_prop (zero_record_anonymous_smt_lang_s1)).
  unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 12 (cons 0 nil))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 12 (cons 0 nil))). repeat constructor; lia.
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 12)) with (x + 12) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    entailer!.
Qed.

End Anonymous_smt_lang_U1ByteProofs.

Section SmtPropPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutSmtProp recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingSmtProp (x : Z) : Assertion :=
  emp.

Lemma StructPaddingSmtProp_to_align : forall x,
  StructPaddingSmtProp x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingSmtProp.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredSmtProp (x : Z) (v : RecordSmtProp) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProp")) "type"))) # Int  |-> v.(SmtProp_type)) **
  (UnionPredAnonymous_smt_lang_U1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProp")) "prop"))) v.(SmtProp_prop)) **
  (StructPaddingSmtProp x).

Definition UndefStructPredSmtProp (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProp")) "type"))) # Int  |->_) **
  (UndefUnionPredAnonymous_smt_lang_U1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "SmtProp")) "prop")))) **
  (StructPaddingSmtProp x).

Lemma store_PredSmtProp_to_undef : forall x v,
  StructPredSmtProp x v |-- UndefStructPredSmtProp x.
Proof.
  intros.
  unfold StructPredSmtProp, UndefStructPredSmtProp.
  sep_apply store_int_undef_store_int.
  sep_apply store_PredAnonymous_smt_lang_U1_to_undef.
  cancel.
Qed.

Lemma undefstore_PredSmtProp_to_align : forall x,
  UndefStructPredSmtProp x |-- store_align_n 16.
Proof.
  intros.
  unfold UndefStructPredSmtProp.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undefstore_PredAnonymous_smt_lang_U1_to_align.
  unfold StructPaddingSmtProp.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (12) (cons (4 * 1) (nil))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite StoreUnionAnonymous_smt_lang_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (12) (cons (4 * 1) (nil))) with 16 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite StoreUnionAnonymous_smt_lang_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; lia).
      entailer!.
Qed.

Lemma store_PredSmtProp_to_align : forall x v,
  StructPredSmtProp x v |-- store_align_n 16.
Proof.
  intros.
  sep_apply store_PredSmtProp_to_undef.
  sep_apply undefstore_PredSmtProp_to_align.
  cancel.
Qed.

End SmtPropPredicates.

Module StoreStructSmtPropAsElement.
  Definition A := RecordSmtProp.
  Definition sizeA := 16.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutSmtProp recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> RecordSmtProp -> Assertion :=
    StructPredSmtProp.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredSmtProp.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_PredSmtProp_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_PredSmtProp_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_PredSmtProp_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructSmtPropAsElement.

Lemma StoreStructSmtPropAsElement_sizeA_eq : StoreStructSmtPropAsElement.sizeA = 16.
Proof.
  unfold StoreStructSmtPropAsElement.sizeA.
try rewrite sizeof_int; try rewrite StoreUnionAnonymous_smt_lang_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int;   lia.
Qed.

Module StructSmtPropArray.
  Import StoreStructSmtPropAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutSmtProp recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructSmtPropAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructSmtPropAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructSmtPropAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructSmtPropAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructSmtPropAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructSmtPropAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructSmtPropAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructSmtPropAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructSmtPropAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructSmtPropAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructSmtPropAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructSmtPropAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructSmtPropAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructSmtPropAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredSmtProp (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredSmtProp (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredSmtProp base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredSmtProp base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredSmtProp (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredSmtProp (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredSmtProp (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredSmtProp (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredSmtProp (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredSmtProp (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredSmtProp (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredSmtProp (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredSmtProp (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredSmtProp (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredSmtProp x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredSmtProp x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredSmtProp x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredSmtProp (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredSmtProp (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredSmtProp (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredSmtProp (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredSmtProp (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredSmtProp (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredSmtProp (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredSmtProp (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredSmtProp (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredSmtProp (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructSmtPropAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructSmtPropAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructSmtPropAsElement.cell StoreStructSmtPropAsElement.undef_cell cell_laws). Qed.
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
End StructSmtPropArray.

Section SmtPropByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutSmtProp recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_PredSmtProp_to_uchar_full : forall x,
  UndefStructPredSmtProp x |-- UCharArray.undef_full x 16.
Proof.
  intros. unfold UndefStructPredSmtProp, StructPaddingSmtProp.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply undefstore_PredAnonymous_smt_lang_U1_to_uchar_full.
  try rewrite sizeof_int; try rewrite StoreUnionAnonymous_smt_lang_U1AsElement_sizeA_eq; try rewrite StoreStructAnonymous_smt_lang_S1AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite StoreStructAnonymous_smt_lang_S2AsElement_sizeA_eq; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_int; 
  try rewrite record_eval_addr_expr_struct_SmtProp_type; try rewrite record_eval_addr_expr_struct_SmtProp_prop; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 12 (nil)))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_PredSmtProp : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 16 |-- UndefStructPredSmtProp x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 12 (nil)))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 12 (nil)))). repeat constructor; lia.
  - unfold UndefStructPredSmtProp, StructPaddingSmtProp. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_SmtProp_type; try rewrite record_eval_addr_expr_struct_SmtProp_prop; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_U1 (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End SmtPropByteProofs.

Section Anonymous_smt_lang_U1ByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutAnonymous_smt_lang_U1 recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma ActiveUndefAnonymous_smt_lang_U1_to_undef_Binary_prop : forall x active,
  ActiveUndefUnionPredAnonymous_smt_lang_U1 x active |-- EX _Binary_prop_padding : RecordAnonymous_smt_lang_S1, (UndefStructPredAnonymous_smt_lang_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop _Binary_prop_padding).
Proof.
  intros. destruct active as [binary_prop_v | unary_prop_v | propvar_v].
  - Exists binary_prop_v.
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
  - Exists (zero_record_anonymous_smt_lang_s1).
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_smt_lang_S2_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 8) with (x + 8 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 8 12 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists (zero_record_anonymous_smt_lang_s1).
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply union_undef_int_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 12 ltac:(lia)).
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_S1 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
Qed.

Lemma UndefAnonymous_smt_lang_U1_to_undef_Binary_prop : forall x,
  UndefUnionPredAnonymous_smt_lang_U1 x |-- EX _Binary_prop_padding : RecordAnonymous_smt_lang_S1, (UndefStructPredAnonymous_smt_lang_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop _Binary_prop_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Intros active.
  sep_apply ActiveUndefAnonymous_smt_lang_U1_to_undef_Binary_prop. entailer!.
Qed.

Lemma PredAnonymous_smt_lang_U1_to_undef_Binary_prop : forall x active,
  UnionPredAnonymous_smt_lang_U1 x active |-- EX _Binary_prop_padding : RecordAnonymous_smt_lang_S1, (UndefStructPredAnonymous_smt_lang_S1 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Binary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop _Binary_prop_padding).
Proof.
  intros. sep_apply store_PredAnonymous_smt_lang_U1_to_undef. sep_apply UndefAnonymous_smt_lang_U1_to_undef_Binary_prop. entailer!.
Qed.

Lemma undef_Binary_prop_to_UndefAnonymous_smt_lang_U1 : forall x _Binary_prop_padding,
(UndefStructPredAnonymous_smt_lang_S1 (x + 0)) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_binary_prop _Binary_prop_padding) |-- UndefUnionPredAnonymous_smt_lang_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Exists (union_anonymous_smt_lang_u1_binary_prop _Binary_prop_padding).
  unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
  entailer!.
Qed.

Lemma ActiveUndefAnonymous_smt_lang_U1_to_undef_Unary_prop : forall x active,
  ActiveUndefUnionPredAnonymous_smt_lang_U1 x active |-- EX _Unary_prop_padding : RecordAnonymous_smt_lang_S2, (UndefStructPredAnonymous_smt_lang_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop _Unary_prop_padding).
Proof.
  intros. destruct active as [binary_prop_v | unary_prop_v | propvar_v].
  - Exists (zero_record_anonymous_smt_lang_s2).
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_smt_lang_S1_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 8 12 ltac:(lia)).
    replace (x + 8 * 1) with (x + 8) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_S2 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists unary_prop_v.
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
  - Exists (zero_record_anonymous_smt_lang_s2).
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply union_undef_int_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 4) with (x + 4 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 4 12 ltac:(lia)).
    sep_apply (UCharArray.undef_full_split_to_undef_full x 8 12 ltac:(lia)).
    replace (x + 8 * 1) with (x + 8) by lia.
  sep_apply (uchar_full_to_undefstore_PredAnonymous_smt_lang_S2 (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
Qed.

Lemma UndefAnonymous_smt_lang_U1_to_undef_Unary_prop : forall x,
  UndefUnionPredAnonymous_smt_lang_U1 x |-- EX _Unary_prop_padding : RecordAnonymous_smt_lang_S2, (UndefStructPredAnonymous_smt_lang_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop _Unary_prop_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Intros active.
  sep_apply ActiveUndefAnonymous_smt_lang_U1_to_undef_Unary_prop. entailer!.
Qed.

Lemma PredAnonymous_smt_lang_U1_to_undef_Unary_prop : forall x active,
  UnionPredAnonymous_smt_lang_U1 x active |-- EX _Unary_prop_padding : RecordAnonymous_smt_lang_S2, (UndefStructPredAnonymous_smt_lang_S2 (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Unary_prop")))) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop _Unary_prop_padding).
Proof.
  intros. sep_apply store_PredAnonymous_smt_lang_U1_to_undef. sep_apply UndefAnonymous_smt_lang_U1_to_undef_Unary_prop. entailer!.
Qed.

Lemma undef_Unary_prop_to_UndefAnonymous_smt_lang_U1 : forall x _Unary_prop_padding,
(UndefStructPredAnonymous_smt_lang_S2 (x + 0)) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_unary_prop _Unary_prop_padding) |-- UndefUnionPredAnonymous_smt_lang_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Exists (union_anonymous_smt_lang_u1_unary_prop _Unary_prop_padding).
  unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
  entailer!.
Qed.

Lemma ActiveUndefAnonymous_smt_lang_U1_to_undef_Propvar : forall x active,
  ActiveUndefUnionPredAnonymous_smt_lang_U1 x active |-- EX _Propvar_padding : Z, ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) # Int |->_) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar _Propvar_padding).
Proof.
  intros. destruct active as [binary_prop_v | unary_prop_v | propvar_v].
  - Exists 0.
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_smt_lang_S1_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 12 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists 0.
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    try rewrite UCharArray.undef_full_empty.
  sep_apply undefstore_PredAnonymous_smt_lang_S2_to_uchar_full.
    try rewrite UCharArray.undef_full_empty.
    replace (x + 8) with (x + 8 * 1) by lia.
    sep_apply (UCharArray.undef_full_merge_to_undef_full x 8 12 ltac:(lia)).
    sep_apply (UCharArray.undef_full_split_to_undef_full x 4 12 ltac:(lia)).
    replace (x + 4 * 1) with (x + 4) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
    try rewrite UCharArray.undef_full_empty.
    entailer!.
  - Exists propvar_v.
    unfold ActiveUndefUnionPredAnonymous_smt_lang_U1, UnionPaddingAnonymous_smt_lang_U1. cbn -[eval_addr_expr]. Intros.
    try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
    try replace (x + 0) with x by lia.
    entailer!.
Qed.

Lemma UndefAnonymous_smt_lang_U1_to_undef_Propvar : forall x,
  UndefUnionPredAnonymous_smt_lang_U1 x |-- EX _Propvar_padding : Z, ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) # Int |->_) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar _Propvar_padding).
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Intros active.
  sep_apply ActiveUndefAnonymous_smt_lang_U1_to_undef_Propvar. entailer!.
Qed.

Lemma PredAnonymous_smt_lang_U1_to_undef_Propvar : forall x active,
  UnionPredAnonymous_smt_lang_U1 x active |-- EX _Propvar_padding : Z, ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_union "anonymous smt_lang union 1")) "Propvar"))) # Int |->_) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar _Propvar_padding).
Proof.
  intros. sep_apply store_PredAnonymous_smt_lang_U1_to_undef. sep_apply UndefAnonymous_smt_lang_U1_to_undef_Propvar. entailer!.
Qed.

Lemma undef_Propvar_to_UndefAnonymous_smt_lang_U1 : forall x _Propvar_padding,
((x + 0) # Int |->_) ** UnionPaddingAnonymous_smt_lang_U1 x (union_anonymous_smt_lang_u1_propvar _Propvar_padding) |-- UndefUnionPredAnonymous_smt_lang_U1 x.
Proof.
  intros. unfold UndefUnionPredAnonymous_smt_lang_U1. Exists (union_anonymous_smt_lang_u1_propvar _Propvar_padding).
  unfold ActiveUndefUnionPredAnonymous_smt_lang_U1. cbn -[eval_addr_expr].
  try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop; try rewrite record_eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar; try lia.
  entailer!.
Qed.

End Anonymous_smt_lang_U1ByteProofs.

Ltac record_strategy_bridge :=
  first [
  ].

Ltac record_strategy_bridge_fold :=
  first [
  ].

End RecordPredicates.
