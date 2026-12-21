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
Require Export SimpleC.EE.QCP_demos_human.avl_def_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "tree" then Some 20
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "tree" then Some 20
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "tree") (String.eqb field "key") then Some (COT_base FET_int)
        else if andb (String.eqb record "tree") (String.eqb field "value") then Some (COT_base FET_int)
        else if andb (String.eqb record "tree") (String.eqb field "height") then Some (COT_base FET_uchar)
        else if andb (String.eqb record "tree") (String.eqb field "lchild") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "tree") (String.eqb field "rchild") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "tree") (String.eqb field "key") then Some (COT_base FET_int)
        else if andb (String.eqb record "tree") (String.eqb field "value") then Some (COT_base FET_int)
        else if andb (String.eqb record "tree") (String.eqb field "height") then Some (COT_base FET_uchar)
        else if andb (String.eqb record "tree") (String.eqb field "lchild") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "tree") (String.eqb field "rchild") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "tree") (String.eqb field "key") then Some 0
        else if andb (String.eqb record "tree") (String.eqb field "value") then Some 4
        else if andb (String.eqb record "tree") (String.eqb field "height") then Some 8
        else if andb (String.eqb record "tree") (String.eqb field "lchild") then Some 12
        else if andb (String.eqb record "tree") (String.eqb field "rchild") then Some 16
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "tree") (String.eqb field "key") then Some 0
        else if andb (String.eqb record "tree") (String.eqb field "value") then Some 4
        else if andb (String.eqb record "tree") (String.eqb field "height") then Some 8
        else if andb (String.eqb record "tree") (String.eqb field "lchild") then Some 12
        else if andb (String.eqb record "tree") (String.eqb field "rchild") then Some 16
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

Lemma sizeof_struct_tree_421 :
  sizeof_front_end_type (FET_struct "tree") = 20.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_tree_421 :
  sizeof_front_end_type (FET_alias "tree") = 20.
Proof. reflexivity. Qed.

Lemma field_address_struct_tree_key_426 : forall base,
  field_address base (COT_base (FET_struct "tree")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_tree_key_426 :
  CNotation.field_type (COT_base (FET_struct "tree")) "key" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_tree_key_426 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "tree")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_tree_value_425 : forall base,
  field_address base (COT_base (FET_struct "tree")) "value" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_tree_value_425 :
  CNotation.field_type (COT_base (FET_struct "tree")) "value" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_tree_value_425 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "tree")) "value")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_tree_height_424 : forall base,
  field_address base (COT_base (FET_struct "tree")) "height" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_tree_height_424 :
  CNotation.field_type (COT_base (FET_struct "tree")) "height" = COT_base FET_uchar.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_tree_height_424 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "tree")) "height")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_tree_lchild_423 : forall base,
  field_address base (COT_base (FET_struct "tree")) "lchild" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_tree_lchild_423 :
  CNotation.field_type (COT_base (FET_struct "tree")) "lchild" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_tree_lchild_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "tree")) "lchild")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_tree_rchild_422 : forall base,
  field_address base (COT_base (FET_struct "tree")) "rchild" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_tree_rchild_422 :
  CNotation.field_type (COT_base (FET_struct "tree")) "rchild" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_tree_rchild_422 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "tree")) "rchild")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_tree_key_421_426 : forall base,
  field_address base (COT_base (FET_alias "tree")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_tree_key_421_426 :
  CNotation.field_type (COT_base (FET_alias "tree")) "key" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_tree_key_421_426 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "tree")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_tree_value_421_425 : forall base,
  field_address base (COT_base (FET_alias "tree")) "value" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_tree_value_421_425 :
  CNotation.field_type (COT_base (FET_alias "tree")) "value" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_tree_value_421_425 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "tree")) "value")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_tree_height_421_424 : forall base,
  field_address base (COT_base (FET_alias "tree")) "height" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_tree_height_421_424 :
  CNotation.field_type (COT_base (FET_alias "tree")) "height" = COT_base FET_uchar.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_tree_height_421_424 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "tree")) "height")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_tree_lchild_421_423 : forall base,
  field_address base (COT_base (FET_alias "tree")) "lchild" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_tree_lchild_421_423 :
  CNotation.field_type (COT_base (FET_alias "tree")) "lchild" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_tree_lchild_421_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "tree")) "lchild")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_tree_rchild_421_422 : forall base,
  field_address base (COT_base (FET_alias "tree")) "rchild" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_tree_rchild_421_422 :
  CNotation.field_type (COT_base (FET_alias "tree")) "rchild" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_tree_rchild_421_422 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "tree")) "rchild")) = base + 16.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayouttree : @RecordLayouttree ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.QCP_demos_human.avl_def_h_program.RecordPredicates(Rules).
End RecordPredicates.
