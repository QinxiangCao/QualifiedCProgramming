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
Require Export SimpleC.EE.Applications_human.mergeablelist.sll_project_def_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "sllb" then Some 8
    else if String.eqb name "sll" then Some 8
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "sllb" then Some 8
    else if String.eqb name "sll" then Some 8
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "sllb") (String.eqb field "head") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sllb") (String.eqb field "ptail") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sll") (String.eqb field "data") then Some (COT_base FET_uint)
        else if andb (String.eqb record "sll") (String.eqb field "next") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "sllb") (String.eqb field "head") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sllb") (String.eqb field "ptail") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "sll") (String.eqb field "data") then Some (COT_base FET_uint)
        else if andb (String.eqb record "sll") (String.eqb field "next") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "sllb") (String.eqb field "head") then Some 0
        else if andb (String.eqb record "sllb") (String.eqb field "ptail") then Some 4
        else if andb (String.eqb record "sll") (String.eqb field "data") then Some 0
        else if andb (String.eqb record "sll") (String.eqb field "next") then Some 4
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "sllb") (String.eqb field "head") then Some 0
        else if andb (String.eqb record "sllb") (String.eqb field "ptail") then Some 4
        else if andb (String.eqb record "sll") (String.eqb field "data") then Some 0
        else if andb (String.eqb record "sll") (String.eqb field "next") then Some 4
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

Lemma sizeof_struct_sllb_458 :
  sizeof_front_end_type (FET_struct "sllb") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_sll_421 :
  sizeof_front_end_type (FET_struct "sll") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_sllb_458 :
  sizeof_front_end_type (FET_alias "sllb") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_sll_421 :
  sizeof_front_end_type (FET_alias "sll") = 8.
Proof. reflexivity. Qed.

Lemma field_address_struct_sllb_head_460 : forall base,
  field_address base (COT_base (FET_struct "sllb")) "head" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sllb_head_460 :
  CNotation.field_type (COT_base (FET_struct "sllb")) "head" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sllb_head_460 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sllb")) "head")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sllb_ptail_459 : forall base,
  field_address base (COT_base (FET_struct "sllb")) "ptail" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sllb_ptail_459 :
  CNotation.field_type (COT_base (FET_struct "sllb")) "ptail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sllb_ptail_459 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sllb")) "ptail")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sll_data_423 : forall base,
  field_address base (COT_base (FET_struct "sll")) "data" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sll_data_423 :
  CNotation.field_type (COT_base (FET_struct "sll")) "data" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sll_data_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sll")) "data")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_sll_next_422 : forall base,
  field_address base (COT_base (FET_struct "sll")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_sll_next_422 :
  CNotation.field_type (COT_base (FET_struct "sll")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_sll_next_422 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "sll")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_sllb_head_458_460 : forall base,
  field_address base (COT_base (FET_alias "sllb")) "head" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_sllb_head_458_460 :
  CNotation.field_type (COT_base (FET_alias "sllb")) "head" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_sllb_head_458_460 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sllb")) "head")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_sllb_ptail_458_459 : forall base,
  field_address base (COT_base (FET_alias "sllb")) "ptail" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_sllb_ptail_458_459 :
  CNotation.field_type (COT_base (FET_alias "sllb")) "ptail" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_sllb_ptail_458_459 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sllb")) "ptail")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_sll_data_421_423 : forall base,
  field_address base (COT_base (FET_alias "sll")) "data" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_sll_data_421_423 :
  CNotation.field_type (COT_base (FET_alias "sll")) "data" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_sll_data_421_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sll")) "data")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_sll_next_421_422 : forall base,
  field_address base (COT_base (FET_alias "sll")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_sll_next_421_422 :
  CNotation.field_type (COT_base (FET_alias "sll")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_sll_next_421_422 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "sll")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutsllb : @RecordLayoutsllb ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutsll : @RecordLayoutsll ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.mergeablelist.sll_project_def_h_program.RecordPredicates(Rules).
End RecordPredicates.
