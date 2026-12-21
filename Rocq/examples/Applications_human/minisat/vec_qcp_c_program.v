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
Require Export SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program.
Require Export SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "vecp" then Some 12
    else if String.eqb name "veci" then Some 12
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "vecp_t" then Some 12
    else if String.eqb name "veci_t" then Some 12
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "vecp") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some (COT_base FET_int)
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "vecp") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "vecp_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "vecp_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "vecp_t") (String.eqb field "ptr") then Some 8
        else if andb (String.eqb record "veci_t") (String.eqb field "size") then Some 0
        else if andb (String.eqb record "veci_t") (String.eqb field "cap") then Some 4
        else if andb (String.eqb record "veci_t") (String.eqb field "ptr") then Some 8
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

Lemma sizeof_struct_vecp_t_623 :
  sizeof_front_end_type (FET_struct "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_veci_t_517 :
  sizeof_front_end_type (FET_struct "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_vecp_662 :
  sizeof_front_end_type (FET_alias "vecp") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_veci_556 :
  sizeof_front_end_type (FET_alias "veci") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_vecp_t_623 :
  sizeof_front_end_type (FET_alias "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_veci_t_517 :
  sizeof_front_end_type (FET_alias "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_vecp_t_size_626 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_size_626 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_size_626 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_cap_625 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_cap_625 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_cap_625 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_ptr_624 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_ptr_624 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_ptr_624 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_size_520 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_size_520 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_size_520 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_cap_519 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_cap_519 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_cap_519 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_ptr_518 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_ptr_518 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_ptr_518 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_size_662_626 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_size_662_626 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_size_662_626 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_cap_662_625 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_cap_662_625 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_cap_662_625 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_ptr_662_624 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_ptr_662_624 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_ptr_662_624 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_size_556_520 : forall base,
  field_address base (COT_base (FET_alias "veci")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_size_556_520 :
  CNotation.field_type (COT_base (FET_alias "veci")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_size_556_520 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_cap_556_519 : forall base,
  field_address base (COT_base (FET_alias "veci")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_cap_556_519 :
  CNotation.field_type (COT_base (FET_alias "veci")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_cap_556_519 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_ptr_556_518 : forall base,
  field_address base (COT_base (FET_alias "veci")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_ptr_556_518 :
  CNotation.field_type (COT_base (FET_alias "veci")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_ptr_556_518 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_size_623_626 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_size_623_626 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_size_623_626 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_cap_623_625 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_cap_623_625 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_cap_623_625 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_ptr_623_624 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_ptr_623_624 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_ptr_623_624 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_size_517_520 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_size_517_520 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_size_517_520 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_cap_517_519 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_cap_517_519 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_cap_517_519 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_ptr_517_518 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_ptr_517_518 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_ptr_517_518 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutvecp_t : @RecordLayoutvecp_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutveci_t : @RecordLayoutveci_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program.RecordPredicates(Rules).
Module Export HeaderPredicates1 := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program.RecordPredicates(Rules).
End RecordPredicates.
