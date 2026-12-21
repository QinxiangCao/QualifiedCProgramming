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
Require Export SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program.
Require Export SimpleC.EE.Applications_human.CDCL.CDCL_qcp_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "sat_data" then Some 24
    else if String.eqb name "clause_data" then Some 16
    else if String.eqb name "var_data" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "sat_data" then Some 24
    else if String.eqb name "clause_data" then Some 16
    else if String.eqb name "var_data" then Some 12
    else if String.eqb name "bool" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "sat_data") (String.eqb field "v_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_maxsize") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cur_dl") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "v_data") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_data") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "state") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "lit_state") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "unassign_num") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "value") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "value") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "ancient") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "dl") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "sat_data") (String.eqb field "v_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_maxsize") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "cur_dl") then Some (COT_base FET_int)
        else if andb (String.eqb record "sat_data") (String.eqb field "v_data") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_data") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "state") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "lit_state") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "unassign_num") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "clause_data") (String.eqb field "value") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "value") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "ancient") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_data") (String.eqb field "dl") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "sat_data") (String.eqb field "v_size") then Some 0
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_size") then Some 4
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_maxsize") then Some 8
        else if andb (String.eqb record "sat_data") (String.eqb field "cur_dl") then Some 12
        else if andb (String.eqb record "sat_data") (String.eqb field "v_data") then Some 16
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_data") then Some 20
        else if andb (String.eqb record "clause_data") (String.eqb field "state") then Some 0
        else if andb (String.eqb record "clause_data") (String.eqb field "lit_state") then Some 4
        else if andb (String.eqb record "clause_data") (String.eqb field "unassign_num") then Some 8
        else if andb (String.eqb record "clause_data") (String.eqb field "value") then Some 12
        else if andb (String.eqb record "var_data") (String.eqb field "value") then Some 0
        else if andb (String.eqb record "var_data") (String.eqb field "ancient") then Some 4
        else if andb (String.eqb record "var_data") (String.eqb field "dl") then Some 8
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "sat_data") (String.eqb field "v_size") then Some 0
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_size") then Some 4
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_maxsize") then Some 8
        else if andb (String.eqb record "sat_data") (String.eqb field "cur_dl") then Some 12
        else if andb (String.eqb record "sat_data") (String.eqb field "v_data") then Some 16
        else if andb (String.eqb record "sat_data") (String.eqb field "cl_data") then Some 20
        else if andb (String.eqb record "clause_data") (String.eqb field "state") then Some 0
        else if andb (String.eqb record "clause_data") (String.eqb field "lit_state") then Some 4
        else if andb (String.eqb record "clause_data") (String.eqb field "unassign_num") then Some 8
        else if andb (String.eqb record "clause_data") (String.eqb field "value") then Some 12
        else if andb (String.eqb record "var_data") (String.eqb field "value") then Some 0
        else if andb (String.eqb record "var_data") (String.eqb field "ancient") then Some 4
        else if andb (String.eqb record "var_data") (String.eqb field "dl") then Some 8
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

Lemma sizeof_struct_sat_data_3 :
  sizeof_front_end_type (FET_struct "sat_data") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_struct_clause_data_2 :
  sizeof_front_end_type (FET_struct "clause_data") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct_var_data_1 :
  sizeof_front_end_type (FET_struct "var_data") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_sat_data_3 :
  sizeof_front_end_type (FET_alias "sat_data") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_alias_clause_data_2 :
  sizeof_front_end_type (FET_alias "clause_data") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_var_data_1 :
  sizeof_front_end_type (FET_alias "var_data") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_bool_1 :
  sizeof_front_end_type (FET_alias "bool") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_sat_data_v_size_1 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "v_size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_v_size_1 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "v_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_v_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "v_size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sat_data_cl_size_2 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "cl_size" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_cl_size_2 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "cl_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_cl_size_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "cl_size")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sat_data_cl_maxsize_3 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "cl_maxsize" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_cl_maxsize_3 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "cl_maxsize" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_cl_maxsize_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "cl_maxsize")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sat_data_cur_dl_4 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "cur_dl" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_cur_dl_4 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "cur_dl" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_cur_dl_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "cur_dl")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sat_data_v_data_5 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "v_data" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_v_data_5 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "v_data" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_v_data_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "v_data")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sat_data_cl_data_6 : forall base,
  field_address base (COT_base (FET_struct "sat_data")) "cl_data" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sat_data_cl_data_6 :
  CNotation.field_type (COT_base (FET_struct "sat_data")) "cl_data" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sat_data_cl_data_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sat_data")) "cl_data")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_data_state_1 : forall base,
  field_address base (COT_base (FET_struct "clause_data")) "state" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_data_state_1 :
  CNotation.field_type (COT_base (FET_struct "clause_data")) "state" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_data_state_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_data")) "state")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_data_lit_state_2 : forall base,
  field_address base (COT_base (FET_struct "clause_data")) "lit_state" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_data_lit_state_2 :
  CNotation.field_type (COT_base (FET_struct "clause_data")) "lit_state" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_data_lit_state_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_data")) "lit_state")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_data_unassign_num_3 : forall base,
  field_address base (COT_base (FET_struct "clause_data")) "unassign_num" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_data_unassign_num_3 :
  CNotation.field_type (COT_base (FET_struct "clause_data")) "unassign_num" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_data_unassign_num_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_data")) "unassign_num")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_clause_data_value_4 : forall base,
  field_address base (COT_base (FET_struct "clause_data")) "value" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_clause_data_value_4 :
  CNotation.field_type (COT_base (FET_struct "clause_data")) "value" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_clause_data_value_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "clause_data")) "value")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_data_value_1 : forall base,
  field_address base (COT_base (FET_struct "var_data")) "value" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_data_value_1 :
  CNotation.field_type (COT_base (FET_struct "var_data")) "value" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_data_value_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_data")) "value")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_data_ancient_2 : forall base,
  field_address base (COT_base (FET_struct "var_data")) "ancient" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_data_ancient_2 :
  CNotation.field_type (COT_base (FET_struct "var_data")) "ancient" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_data_ancient_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_data")) "ancient")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_data_dl_3 : forall base,
  field_address base (COT_base (FET_struct "var_data")) "dl" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_data_dl_3 :
  CNotation.field_type (COT_base (FET_struct "var_data")) "dl" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_data_dl_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_data")) "dl")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_v_size_3_1 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "v_size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_v_size_3_1 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "v_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_v_size_3_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "v_size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_cl_size_3_2 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "cl_size" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_cl_size_3_2 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "cl_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_cl_size_3_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "cl_size")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_cl_maxsize_3_3 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "cl_maxsize" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_cl_maxsize_3_3 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "cl_maxsize" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_cl_maxsize_3_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "cl_maxsize")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_cur_dl_3_4 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "cur_dl" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_cur_dl_3_4 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "cur_dl" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_cur_dl_3_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "cur_dl")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_v_data_3_5 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "v_data" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_v_data_3_5 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "v_data" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_v_data_3_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "v_data")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_sat_data_cl_data_3_6 : forall base,
  field_address base (COT_base (FET_alias "sat_data")) "cl_data" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_sat_data_cl_data_3_6 :
  CNotation.field_type (COT_base (FET_alias "sat_data")) "cl_data" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_sat_data_cl_data_3_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sat_data")) "cl_data")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_data_state_2_1 : forall base,
  field_address base (COT_base (FET_alias "clause_data")) "state" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_data_state_2_1 :
  CNotation.field_type (COT_base (FET_alias "clause_data")) "state" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_data_state_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_data")) "state")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_data_lit_state_2_2 : forall base,
  field_address base (COT_base (FET_alias "clause_data")) "lit_state" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_data_lit_state_2_2 :
  CNotation.field_type (COT_base (FET_alias "clause_data")) "lit_state" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_data_lit_state_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_data")) "lit_state")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_data_unassign_num_2_3 : forall base,
  field_address base (COT_base (FET_alias "clause_data")) "unassign_num" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_data_unassign_num_2_3 :
  CNotation.field_type (COT_base (FET_alias "clause_data")) "unassign_num" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_data_unassign_num_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_data")) "unassign_num")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_clause_data_value_2_4 : forall base,
  field_address base (COT_base (FET_alias "clause_data")) "value" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_clause_data_value_2_4 :
  CNotation.field_type (COT_base (FET_alias "clause_data")) "value" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_clause_data_value_2_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "clause_data")) "value")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_data_value_1_1 : forall base,
  field_address base (COT_base (FET_alias "var_data")) "value" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_data_value_1_1 :
  CNotation.field_type (COT_base (FET_alias "var_data")) "value" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_data_value_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_data")) "value")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_data_ancient_1_2 : forall base,
  field_address base (COT_base (FET_alias "var_data")) "ancient" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_data_ancient_1_2 :
  CNotation.field_type (COT_base (FET_alias "var_data")) "ancient" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_data_ancient_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_data")) "ancient")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_data_dl_1_3 : forall base,
  field_address base (COT_base (FET_alias "var_data")) "dl" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_data_dl_1_3 :
  CNotation.field_type (COT_base (FET_alias "var_data")) "dl" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_data_dl_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_data")) "dl")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutsat_data : @RecordLayoutsat_data ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutclause_data : @RecordLayoutclause_data ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutvar_data : @RecordLayoutvar_data ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_compat_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates1 := SimpleC.EE.Applications_human.CDCL.CDCL_qcp_h_program.RecordPredicates(Rules).
End RecordPredicates.
