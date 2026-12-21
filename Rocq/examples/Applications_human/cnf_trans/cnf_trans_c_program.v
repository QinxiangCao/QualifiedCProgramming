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
Require Export SimpleC.EE.Applications_human.cnf_trans.smt_lang_h_program.
Require Export SimpleC.EE.Applications_human.cnf_trans.cnf_trans_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "PreData" then Some 12
    else if String.eqb name "cnf_list" then Some 12
    else if String.eqb name "SmtProplist" then Some 8
    else if String.eqb name "anonymous smt_lang struct 2" then Some 8
    else if String.eqb name "anonymous smt_lang struct 1" then Some 12
    else if String.eqb name "SmtProp" then Some 16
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
    if String.eqb name "PreData" then Some 12
    else if String.eqb name "cnf_list" then Some 12
    else if String.eqb name "SmtProplist" then Some 8
    else if String.eqb name "SmtProp" then Some 16
    else if String.eqb name "SmtPropType" then Some 4
    else if String.eqb name "SmtPropUop" then Some 4
    else if String.eqb name "SmtPropBop" then Some 4
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "PreData") (String.eqb field "cnf_res") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "PreData") (String.eqb field "prop_cnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "PreData") (String.eqb field "clause_cnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "cnf_list") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "cnf_list") (String.eqb field "clause") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "cnf_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropUop"))
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some (COT_base (FET_alias "SmtPropBop"))
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some (COT_base (FET_alias "SmtPropType"))
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some (COT_base (FET_union "anonymous smt_lang union 1"))
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 1"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some (COT_base (FET_struct "anonymous smt_lang struct 2"))
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some (COT_base FET_int)
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "PreData") (String.eqb field "cnf_res") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "PreData") (String.eqb field "prop_cnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "PreData") (String.eqb field "clause_cnt") then Some (COT_base FET_int)
        else if andb (String.eqb record "cnf_list") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "cnf_list") (String.eqb field "clause") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "cnf_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some (COT_base FET_ptr)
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
        if andb (String.eqb record "PreData") (String.eqb field "cnf_res") then Some 0
        else if andb (String.eqb record "PreData") (String.eqb field "prop_cnt") then Some 4
        else if andb (String.eqb record "PreData") (String.eqb field "clause_cnt") then Some 8
        else if andb (String.eqb record "cnf_list") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "cnf_list") (String.eqb field "clause") then Some 4
        else if andb (String.eqb record "cnf_list") (String.eqb field "next") then Some 8
        else if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some 0
        else if andb (String.eqb record "SmtProplist") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 2") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop1") then Some 4
        else if andb (String.eqb record "anonymous smt_lang struct 1") (String.eqb field "prop2") then Some 8
        else if andb (String.eqb record "SmtProp") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "SmtProp") (String.eqb field "prop") then Some 4
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Binary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Unary_prop") then Some 0
        else if andb (String.eqb record "anonymous smt_lang union 1") (String.eqb field "Propvar") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "PreData") (String.eqb field "cnf_res") then Some 0
        else if andb (String.eqb record "PreData") (String.eqb field "prop_cnt") then Some 4
        else if andb (String.eqb record "PreData") (String.eqb field "clause_cnt") then Some 8
        else if andb (String.eqb record "cnf_list") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "cnf_list") (String.eqb field "clause") then Some 4
        else if andb (String.eqb record "cnf_list") (String.eqb field "next") then Some 8
        else if andb (String.eqb record "SmtProplist") (String.eqb field "prop") then Some 0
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
#[export] Existing Instance ProgramCEnv | 0.
#[export] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_PreData_671 :
  sizeof_front_end_type (FET_struct "PreData") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_cnf_list_630 :
  sizeof_front_end_type (FET_struct "cnf_list") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_SmtProplist_592 :
  sizeof_front_end_type (FET_struct "SmtProplist") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_smt_lang_struct_2_476 :
  sizeof_front_end_type (FET_struct "anonymous smt_lang struct 2") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_smt_lang_struct_1_436 :
  sizeof_front_end_type (FET_struct "anonymous smt_lang struct 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_SmtProp_435 :
  sizeof_front_end_type (FET_struct "SmtProp") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_smt_lang_union_1_513 :
  sizeof_front_end_type (FET_union "anonymous smt_lang union 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropType_430 :
  sizeof_front_end_type (FET_enum "SmtPropType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropUop_427 :
  sizeof_front_end_type (FET_enum "SmtPropUop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_SmtPropBop_421 :
  sizeof_front_end_type (FET_enum "SmtPropBop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_PreData_711 :
  sizeof_front_end_type (FET_alias "PreData") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_cnf_list_670 :
  sizeof_front_end_type (FET_alias "cnf_list") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtProplist_629 :
  sizeof_front_end_type (FET_alias "SmtProplist") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtProp_591 :
  sizeof_front_end_type (FET_alias "SmtProp") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropType_434 :
  sizeof_front_end_type (FET_alias "SmtPropType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropUop_429 :
  sizeof_front_end_type (FET_alias "SmtPropUop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_SmtPropBop_426 :
  sizeof_front_end_type (FET_alias "SmtPropBop") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_PreData_cnf_res_674 : forall base,
  field_address base (COT_base (FET_struct "PreData")) "cnf_res" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_PreData_cnf_res_674 :
  CNotation.field_type (COT_base (FET_struct "PreData")) "cnf_res" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_PreData_cnf_res_674 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "PreData")) "cnf_res")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_PreData_prop_cnt_673 : forall base,
  field_address base (COT_base (FET_struct "PreData")) "prop_cnt" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_PreData_prop_cnt_673 :
  CNotation.field_type (COT_base (FET_struct "PreData")) "prop_cnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_PreData_prop_cnt_673 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "PreData")) "prop_cnt")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_PreData_clause_cnt_672 : forall base,
  field_address base (COT_base (FET_struct "PreData")) "clause_cnt" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_PreData_clause_cnt_672 :
  CNotation.field_type (COT_base (FET_struct "PreData")) "clause_cnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_PreData_clause_cnt_672 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "PreData")) "clause_cnt")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_cnf_list_size_633 : forall base,
  field_address base (COT_base (FET_struct "cnf_list")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_cnf_list_size_633 :
  CNotation.field_type (COT_base (FET_struct "cnf_list")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_cnf_list_size_633 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "cnf_list")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_cnf_list_clause_632 : forall base,
  field_address base (COT_base (FET_struct "cnf_list")) "clause" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_cnf_list_clause_632 :
  CNotation.field_type (COT_base (FET_struct "cnf_list")) "clause" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_cnf_list_clause_632 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "cnf_list")) "clause")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_cnf_list_next_631 : forall base,
  field_address base (COT_base (FET_struct "cnf_list")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_cnf_list_next_631 :
  CNotation.field_type (COT_base (FET_struct "cnf_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_cnf_list_next_631 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "cnf_list")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProplist_prop_594 : forall base,
  field_address base (COT_base (FET_struct "SmtProplist")) "prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProplist_prop_594 :
  CNotation.field_type (COT_base (FET_struct "SmtProplist")) "prop" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProplist_prop_594 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProplist")) "prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProplist_next_593 : forall base,
  field_address base (COT_base (FET_struct "SmtProplist")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProplist_next_593 :
  CNotation.field_type (COT_base (FET_struct "SmtProplist")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProplist_next_593 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProplist")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_2_op_478 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_2_op_478 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 2")) "op" = COT_base (FET_alias "SmtPropUop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_2_op_478 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 2")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_2_prop1_477 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_2_prop1_477 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 2")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_2_prop1_477 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 2")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_op_439 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_op_439 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "op" = COT_base (FET_alias "SmtPropBop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_op_439 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_prop1_438 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_prop1_438 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop1_438 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_smt_lang_struct_1_prop2_437 : forall base,
  field_address base (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_smt_lang_struct_1_prop2_437 :
  CNotation.field_type (COT_base (FET_struct "anonymous smt_lang struct 1")) "prop2" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_smt_lang_struct_1_prop2_437 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous smt_lang struct 1")) "prop2")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProp_type_556 : forall base,
  field_address base (COT_base (FET_struct "SmtProp")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProp_type_556 :
  CNotation.field_type (COT_base (FET_struct "SmtProp")) "type" = COT_base (FET_alias "SmtPropType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProp_type_556 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProp")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_SmtProp_prop_555 : forall base,
  field_address base (COT_base (FET_struct "SmtProp")) "prop" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_SmtProp_prop_555 :
  CNotation.field_type (COT_base (FET_struct "SmtProp")) "prop" = COT_base (FET_union "anonymous smt_lang union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_SmtProp_prop_555 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "SmtProp")) "prop")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Binary_prop_516 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Binary_prop_516 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Binary_prop" = COT_base (FET_struct "anonymous smt_lang struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Binary_prop_516 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Binary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Unary_prop_515 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Unary_prop_515 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Unary_prop" = COT_base (FET_struct "anonymous smt_lang struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Unary_prop_515 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Unary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_smt_lang_union_1_Propvar_514 : forall base,
  field_address base (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_smt_lang_union_1_Propvar_514 :
  CNotation.field_type (COT_base (FET_union "anonymous smt_lang union 1")) "Propvar" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_smt_lang_union_1_Propvar_514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous smt_lang union 1")) "Propvar")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_PreData_cnf_res_711_674 : forall base,
  field_address base (COT_base (FET_alias "PreData")) "cnf_res" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_PreData_cnf_res_711_674 :
  CNotation.field_type (COT_base (FET_alias "PreData")) "cnf_res" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_PreData_cnf_res_711_674 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "PreData")) "cnf_res")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_PreData_prop_cnt_711_673 : forall base,
  field_address base (COT_base (FET_alias "PreData")) "prop_cnt" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_PreData_prop_cnt_711_673 :
  CNotation.field_type (COT_base (FET_alias "PreData")) "prop_cnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_PreData_prop_cnt_711_673 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "PreData")) "prop_cnt")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_PreData_clause_cnt_711_672 : forall base,
  field_address base (COT_base (FET_alias "PreData")) "clause_cnt" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_PreData_clause_cnt_711_672 :
  CNotation.field_type (COT_base (FET_alias "PreData")) "clause_cnt" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_PreData_clause_cnt_711_672 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "PreData")) "clause_cnt")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_cnf_list_size_670_633 : forall base,
  field_address base (COT_base (FET_alias "cnf_list")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_cnf_list_size_670_633 :
  CNotation.field_type (COT_base (FET_alias "cnf_list")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_cnf_list_size_670_633 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "cnf_list")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_cnf_list_clause_670_632 : forall base,
  field_address base (COT_base (FET_alias "cnf_list")) "clause" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_cnf_list_clause_670_632 :
  CNotation.field_type (COT_base (FET_alias "cnf_list")) "clause" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_cnf_list_clause_670_632 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "cnf_list")) "clause")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_cnf_list_next_670_631 : forall base,
  field_address base (COT_base (FET_alias "cnf_list")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_cnf_list_next_670_631 :
  CNotation.field_type (COT_base (FET_alias "cnf_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_cnf_list_next_670_631 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "cnf_list")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProplist_prop_629_594 : forall base,
  field_address base (COT_base (FET_alias "SmtProplist")) "prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProplist_prop_629_594 :
  CNotation.field_type (COT_base (FET_alias "SmtProplist")) "prop" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProplist_prop_629_594 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProplist")) "prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProplist_next_629_593 : forall base,
  field_address base (COT_base (FET_alias "SmtProplist")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProplist_next_629_593 :
  CNotation.field_type (COT_base (FET_alias "SmtProplist")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProplist_next_629_593 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProplist")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProp_type_591_556 : forall base,
  field_address base (COT_base (FET_alias "SmtProp")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProp_type_591_556 :
  CNotation.field_type (COT_base (FET_alias "SmtProp")) "type" = COT_base (FET_alias "SmtPropType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProp_type_591_556 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProp")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_SmtProp_prop_591_555 : forall base,
  field_address base (COT_base (FET_alias "SmtProp")) "prop" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_SmtProp_prop_591_555 :
  CNotation.field_type (COT_base (FET_alias "SmtProp")) "prop" = COT_base (FET_union "anonymous smt_lang union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_SmtProp_prop_591_555 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "SmtProp")) "prop")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_2_op_476_478 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 2")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_2_op_476_478 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 2")) "op" = COT_base (FET_alias "SmtPropUop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_2_op_476_478 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 2")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_476_477 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 2")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_476_477 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 2")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_2_prop1_476_477 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 2")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_op_436_439 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_op_436_439 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "op" = COT_base (FET_alias "SmtPropBop").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_op_436_439 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_436_438 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_436_438 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop1" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_prop1_436_438 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "prop1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_436_437 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop2" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_436_437 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang struct 1")) "prop2" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_smt_lang_struct_1_prop2_436_437 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang struct 1")) "prop2")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_513_516 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Binary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_513_516 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Binary_prop" = COT_base (FET_struct "anonymous smt_lang struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Binary_prop_513_516 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Binary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_513_515 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Unary_prop" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_513_515 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Unary_prop" = COT_base (FET_struct "anonymous smt_lang struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Unary_prop_513_515 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Unary_prop")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_smt_lang_union_1_Propvar_513_514 : forall base,
  field_address base (COT_base (FET_alias "anonymous smt_lang union 1")) "Propvar" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_smt_lang_union_1_Propvar_513_514 :
  CNotation.field_type (COT_base (FET_alias "anonymous smt_lang union 1")) "Propvar" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_smt_lang_union_1_Propvar_513_514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous smt_lang union 1")) "Propvar")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutPreData : @RecordLayoutPreData ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutcnf_list : @RecordLayoutcnf_list ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutSmtProplist : @RecordLayoutSmtProplist ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutSmtProp : @RecordLayoutSmtProp ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.cnf_trans.smt_lang_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates1 := SimpleC.EE.Applications_human.cnf_trans.cnf_trans_h_program.RecordPredicates(Rules).
End RecordPredicates.
