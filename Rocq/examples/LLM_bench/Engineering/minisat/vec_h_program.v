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
#[local] Existing Instance ProgramCEnv | 0.
#[local] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_vecp_t_2 :
  sizeof_front_end_type (FET_struct "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_veci_t_1 :
  sizeof_front_end_type (FET_struct "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_vecp_2 :
  sizeof_front_end_type (FET_alias "vecp") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_veci_1 :
  sizeof_front_end_type (FET_alias "veci") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_vecp_t_2 :
  sizeof_front_end_type (FET_alias "vecp_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_veci_t_1 :
  sizeof_front_end_type (FET_alias "veci_t") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_vecp_t_size_1 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_size_1 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_cap_2 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_cap_2 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_cap_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_vecp_t_ptr_3 : forall base,
  field_address base (COT_base (FET_struct "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_vecp_t_ptr_3 :
  CNotation.field_type (COT_base (FET_struct "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_vecp_t_ptr_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_size_1 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_size_1 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_size_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_cap_2 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_cap_2 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_cap_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_veci_t_ptr_3 : forall base,
  field_address base (COT_base (FET_struct "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_veci_t_ptr_3 :
  CNotation.field_type (COT_base (FET_struct "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_veci_t_ptr_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_size_2_1 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_size_2_1 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_size_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_cap_2_2 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_cap_2_2 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_cap_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_vecp_ptr_2_3 : forall base,
  field_address base (COT_base (FET_alias "vecp")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_vecp_ptr_2_3 :
  CNotation.field_type (COT_base (FET_alias "vecp")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_vecp_ptr_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_size_1_1 : forall base,
  field_address base (COT_base (FET_alias "veci")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_size_1_1 :
  CNotation.field_type (COT_base (FET_alias "veci")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_size_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_cap_1_2 : forall base,
  field_address base (COT_base (FET_alias "veci")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_cap_1_2 :
  CNotation.field_type (COT_base (FET_alias "veci")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_cap_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_veci_ptr_1_3 : forall base,
  field_address base (COT_base (FET_alias "veci")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_veci_ptr_1_3 :
  CNotation.field_type (COT_base (FET_alias "veci")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_veci_ptr_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_size_2_1 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_size_2_1 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_size_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_cap_2_2 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_cap_2_2 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_cap_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_vecp_t_ptr_2_3 : forall base,
  field_address base (COT_base (FET_alias "vecp_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_vecp_t_ptr_2_3 :
  CNotation.field_type (COT_base (FET_alias "vecp_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_vecp_t_ptr_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "vecp_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_size_1_1 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "size" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_size_1_1 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_size_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "size")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_cap_1_2 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "cap" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_cap_1_2 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "cap" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_cap_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "cap")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_veci_t_ptr_1_3 : forall base,
  field_address base (COT_base (FET_alias "veci_t")) "ptr" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_veci_t_ptr_1_3 :
  CNotation.field_type (COT_base (FET_alias "veci_t")) "ptr" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_veci_t_ptr_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "veci_t")) "ptr")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutvecp_t `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutvecp_t_sizeof : sizeof_front_end_type_opt (FET_struct "vecp_t") = Some 12;
  RecordLayoutvecp_t_type_size : field_type_opt (COT_base (FET_struct "vecp_t")) "size" = Some (COT_base FET_int);
  RecordLayoutvecp_t_address_size : forall x, field_address_opt x (COT_base (FET_struct "vecp_t")) "size" = Some (x + 0);
  RecordLayoutvecp_t_type_cap : field_type_opt (COT_base (FET_struct "vecp_t")) "cap" = Some (COT_base FET_int);
  RecordLayoutvecp_t_address_cap : forall x, field_address_opt x (COT_base (FET_struct "vecp_t")) "cap" = Some (x + 4);
  RecordLayoutvecp_t_type_ptr : field_type_opt (COT_base (FET_struct "vecp_t")) "ptr" = Some (COT_base FET_ptr);
  RecordLayoutvecp_t_address_ptr : forall x, field_address_opt x (COT_base (FET_struct "vecp_t")) "ptr" = Some (x + 8)
}.

Section RecordLayoutvecp_tFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutvecp_t recordCEnv arch}.
Lemma record_eval_addr_expr_struct_vecp_t_size (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "vecp_t")) "size" = x + 0).
  unfold field_address. rewrite (@RecordLayoutvecp_t_address_size recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_vecp_t_cap (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "vecp_t")) "cap" = x + 4).
  unfold field_address. rewrite (@RecordLayoutvecp_t_address_cap recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_vecp_t_ptr (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "vecp_t")) "ptr" = x + 8).
  unfold field_address. rewrite (@RecordLayoutvecp_t_address_ptr recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutvecp_tFacts.

Record Recordvecp_t : Type := make_record_vecp_t {
  vecp_t_size : Z;
  vecp_t_cap : Z;
  vecp_t_ptr : Z
}.

Definition zero_record_vecp_t : Recordvecp_t :=
  make_record_vecp_t 0 0 0.

#[export] Instance program_RecordLayoutvecp_t : @RecordLayoutvecp_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutveci_t `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutveci_t_sizeof : sizeof_front_end_type_opt (FET_struct "veci_t") = Some 12;
  RecordLayoutveci_t_type_size : field_type_opt (COT_base (FET_struct "veci_t")) "size" = Some (COT_base FET_int);
  RecordLayoutveci_t_address_size : forall x, field_address_opt x (COT_base (FET_struct "veci_t")) "size" = Some (x + 0);
  RecordLayoutveci_t_type_cap : field_type_opt (COT_base (FET_struct "veci_t")) "cap" = Some (COT_base FET_int);
  RecordLayoutveci_t_address_cap : forall x, field_address_opt x (COT_base (FET_struct "veci_t")) "cap" = Some (x + 4);
  RecordLayoutveci_t_type_ptr : field_type_opt (COT_base (FET_struct "veci_t")) "ptr" = Some (COT_base FET_ptr);
  RecordLayoutveci_t_address_ptr : forall x, field_address_opt x (COT_base (FET_struct "veci_t")) "ptr" = Some (x + 8)
}.

Section RecordLayoutveci_tFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutveci_t recordCEnv arch}.
Lemma record_eval_addr_expr_struct_veci_t_size (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "veci_t")) "size" = x + 0).
  unfold field_address. rewrite (@RecordLayoutveci_t_address_size recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_veci_t_cap (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "veci_t")) "cap" = x + 4).
  unfold field_address. rewrite (@RecordLayoutveci_t_address_cap recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_veci_t_ptr (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "veci_t")) "ptr" = x + 8).
  unfold field_address. rewrite (@RecordLayoutveci_t_address_ptr recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutveci_tFacts.

Record Recordveci_t : Type := make_record_veci_t {
  veci_t_size : Z;
  veci_t_cap : Z;
  veci_t_ptr : Z
}.

Definition zero_record_veci_t : Recordveci_t :=
  make_record_veci_t 0 0 0.

#[export] Instance program_RecordLayoutveci_t : @RecordLayoutveci_t ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance : Inhabited Recordvecp_t :=
  {| inhabitant := zero_record_vecp_t |}.

#[export] Instance : Inhabited Recordveci_t :=
  {| inhabitant := zero_record_veci_t |}.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Section vecp_tPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutvecp_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingvecp_t (x : Z) : Assertion :=
  emp.

Lemma StructPaddingvecp_t_to_align : forall x,
  StructPaddingvecp_t x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingvecp_t.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredvecp_t (x : Z) (v : Recordvecp_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "size"))) # Int  |-> v.(vecp_t_size)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "cap"))) # Int  |-> v.(vecp_t_cap)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "ptr"))) # Ptr  |-> v.(vecp_t_ptr)) **
  (StructPaddingvecp_t x).

Definition UndefStructPredvecp_t (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "size"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "cap"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "vecp_t")) "ptr"))) # Ptr  |->_) **
  (StructPaddingvecp_t x).

Lemma store_Predvecp_t_to_undef : forall x v,
  StructPredvecp_t x v |-- UndefStructPredvecp_t x.
Proof.
  intros.
  unfold StructPredvecp_t, UndefStructPredvecp_t.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Predvecp_t_to_align : forall x,
  UndefStructPredvecp_t x |-- store_align_n 12.
Proof.
  intros.
  unfold UndefStructPredvecp_t.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingvecp_t.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (nil)))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (nil)))) with 12 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_Predvecp_t_to_align : forall x v,
  StructPredvecp_t x v |-- store_align_n 12.
Proof.
  intros.
  sep_apply store_Predvecp_t_to_undef.
  sep_apply undefstore_Predvecp_t_to_align.
  cancel.
Qed.

End vecp_tPredicates.

Module StoreStructvecp_tAsElement.
  Definition A := Recordvecp_t.
  Definition sizeA := 12.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutvecp_t recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordvecp_t -> Assertion :=
    StructPredvecp_t.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredvecp_t.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predvecp_t_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predvecp_t_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predvecp_t_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructvecp_tAsElement.

Lemma StoreStructvecp_tAsElement_sizeA_eq : StoreStructvecp_tAsElement.sizeA = 12.
Proof.
  unfold StoreStructvecp_tAsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module Structvecp_tArray.
  Import StoreStructvecp_tAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutvecp_t recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructvecp_tAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructvecp_tAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructvecp_tAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructvecp_tAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructvecp_tAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructvecp_tAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructvecp_tAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructvecp_tAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructvecp_tAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructvecp_tAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructvecp_tAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructvecp_tAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructvecp_tAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructvecp_tAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredvecp_t (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredvecp_t (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredvecp_t base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredvecp_t base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredvecp_t (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredvecp_t (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredvecp_t (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredvecp_t (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredvecp_t (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredvecp_t (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredvecp_t (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredvecp_t (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredvecp_t (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredvecp_t (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredvecp_t x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredvecp_t x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredvecp_t x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredvecp_t (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredvecp_t (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredvecp_t (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredvecp_t (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredvecp_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredvecp_t (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredvecp_t (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredvecp_t (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredvecp_t (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredvecp_t (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructvecp_tAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructvecp_tAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructvecp_tAsElement.cell StoreStructvecp_tAsElement.undef_cell cell_laws). Qed.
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
End Structvecp_tArray.

Section vecp_tByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutvecp_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predvecp_t_to_uchar_full : forall x,
  UndefStructPredvecp_t x |-- UCharArray.undef_full x 12.
Proof.
  intros. unfold UndefStructPredvecp_t, StructPaddingvecp_t.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_vecp_t_size; try rewrite record_eval_addr_expr_struct_vecp_t_cap; try rewrite record_eval_addr_expr_struct_vecp_t_ptr; try lia.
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

Lemma uchar_full_to_undefstore_Predvecp_t : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 12 |-- UndefStructPredvecp_t x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (nil))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (nil))))). repeat constructor; lia.
  - unfold UndefStructPredvecp_t, StructPaddingvecp_t. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_vecp_t_size; try rewrite record_eval_addr_expr_struct_vecp_t_cap; try rewrite record_eval_addr_expr_struct_vecp_t_ptr; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_int (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End vecp_tByteProofs.

Section veci_tPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutveci_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddingveci_t (x : Z) : Assertion :=
  emp.

Lemma StructPaddingveci_t_to_align : forall x,
  StructPaddingveci_t x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddingveci_t.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredveci_t (x : Z) (v : Recordveci_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "size"))) # Int  |-> v.(veci_t_size)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "cap"))) # Int  |-> v.(veci_t_cap)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "ptr"))) # Ptr  |-> v.(veci_t_ptr)) **
  (StructPaddingveci_t x).

Definition UndefStructPredveci_t (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "size"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "cap"))) # Int  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "veci_t")) "ptr"))) # Ptr  |->_) **
  (StructPaddingveci_t x).

Lemma store_Predveci_t_to_undef : forall x v,
  StructPredveci_t x v |-- UndefStructPredveci_t x.
Proof.
  intros.
  unfold StructPredveci_t, UndefStructPredveci_t.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Predveci_t_to_align : forall x,
  UndefStructPredveci_t x |-- store_align_n 12.
Proof.
  intros.
  unfold UndefStructPredveci_t.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddingveci_t.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (nil)))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (4 * 1) (cons (4 * 1) (nil)))) with 12 by (simpl store_align_chunks_size; try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_Predveci_t_to_align : forall x v,
  StructPredveci_t x v |-- store_align_n 12.
Proof.
  intros.
  sep_apply store_Predveci_t_to_undef.
  sep_apply undefstore_Predveci_t_to_align.
  cancel.
Qed.

End veci_tPredicates.

Module StoreStructveci_tAsElement.
  Definition A := Recordveci_t.
  Definition sizeA := 12.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutveci_t recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordveci_t -> Assertion :=
    StructPredveci_t.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredveci_t.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predveci_t_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predveci_t_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predveci_t_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructveci_tAsElement.

Lemma StoreStructveci_tAsElement_sizeA_eq : StoreStructveci_tAsElement.sizeA = 12.
Proof.
  unfold StoreStructveci_tAsElement.sizeA.
try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module Structveci_tArray.
  Import StoreStructveci_tAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutveci_t recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructveci_tAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructveci_tAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructveci_tAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructveci_tAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructveci_tAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructveci_tAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructveci_tAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructveci_tAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructveci_tAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructveci_tAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructveci_tAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructveci_tAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructveci_tAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructveci_tAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredveci_t (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredveci_t (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredveci_t base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredveci_t base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredveci_t (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredveci_t (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredveci_t (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredveci_t (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredveci_t (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredveci_t (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredveci_t (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredveci_t (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredveci_t (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredveci_t (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredveci_t x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredveci_t x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredveci_t x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredveci_t (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredveci_t (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredveci_t (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredveci_t (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredveci_t (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredveci_t (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredveci_t (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredveci_t (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredveci_t (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredveci_t (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructveci_tAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructveci_tAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructveci_tAsElement.cell StoreStructveci_tAsElement.undef_cell cell_laws). Qed.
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
End Structveci_tArray.

Section veci_tByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutveci_t recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predveci_t_to_uchar_full : forall x,
  UndefStructPredveci_t x |-- UCharArray.undef_full x 12.
Proof.
  intros. unfold UndefStructPredveci_t, StructPaddingveci_t.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_int_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_int; try rewrite sizeof_int; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_veci_t_size; try rewrite record_eval_addr_expr_struct_veci_t_cap; try rewrite record_eval_addr_expr_struct_veci_t_ptr; try lia.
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

Lemma uchar_full_to_undefstore_Predveci_t : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 12 |-- UndefStructPredveci_t x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (nil))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (nil))))). repeat constructor; lia.
  - unfold UndefStructPredveci_t, StructPaddingveci_t. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_veci_t_size; try rewrite record_eval_addr_expr_struct_veci_t_cap; try rewrite record_eval_addr_expr_struct_veci_t_ptr; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
  sep_apply (union_uchar_full_to_undef_int (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_int (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End veci_tByteProofs.

End RecordPredicates.
