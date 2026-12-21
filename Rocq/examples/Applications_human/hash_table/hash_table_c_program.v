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
Require Export SimpleC.EE.Applications_human.hash_table.hash_table_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "hashtbl" then Some 24
    else if String.eqb name "ht_node" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "ht_free_fn" then Some 4
    else if String.eqb name "ht_equal_fn" then Some 4
    else if String.eqb name "ht_hash_fn" then Some 4
    else if String.eqb name "uint" then Some 4
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "hashtbl" then Some 24
    else if String.eqb name "ht_node" then Some 12
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "hashtbl") (String.eqb field "hash") then Some (COT_base (FET_alias "ht_hash_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "equal") then Some (COT_base (FET_alias "ht_equal_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "key_free") then Some (COT_base (FET_alias "ht_free_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "value_free") then Some (COT_base (FET_alias "ht_free_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "capacity") then Some (COT_base (FET_alias "uint"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "bucks") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "key") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "val") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "next") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "hashtbl") (String.eqb field "hash") then Some (COT_base (FET_alias "ht_hash_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "equal") then Some (COT_base (FET_alias "ht_equal_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "key_free") then Some (COT_base (FET_alias "ht_free_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "value_free") then Some (COT_base (FET_alias "ht_free_fn"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "capacity") then Some (COT_base (FET_alias "uint"))
        else if andb (String.eqb record "hashtbl") (String.eqb field "bucks") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "key") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "val") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "ht_node") (String.eqb field "next") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "hashtbl") (String.eqb field "hash") then Some 0
        else if andb (String.eqb record "hashtbl") (String.eqb field "equal") then Some 4
        else if andb (String.eqb record "hashtbl") (String.eqb field "key_free") then Some 8
        else if andb (String.eqb record "hashtbl") (String.eqb field "value_free") then Some 12
        else if andb (String.eqb record "hashtbl") (String.eqb field "capacity") then Some 16
        else if andb (String.eqb record "hashtbl") (String.eqb field "bucks") then Some 20
        else if andb (String.eqb record "ht_node") (String.eqb field "key") then Some 0
        else if andb (String.eqb record "ht_node") (String.eqb field "val") then Some 4
        else if andb (String.eqb record "ht_node") (String.eqb field "next") then Some 8
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "hashtbl") (String.eqb field "hash") then Some 0
        else if andb (String.eqb record "hashtbl") (String.eqb field "equal") then Some 4
        else if andb (String.eqb record "hashtbl") (String.eqb field "key_free") then Some 8
        else if andb (String.eqb record "hashtbl") (String.eqb field "value_free") then Some 12
        else if andb (String.eqb record "hashtbl") (String.eqb field "capacity") then Some 16
        else if andb (String.eqb record "hashtbl") (String.eqb field "bucks") then Some 20
        else if andb (String.eqb record "ht_node") (String.eqb field "key") then Some 0
        else if andb (String.eqb record "ht_node") (String.eqb field "val") then Some 4
        else if andb (String.eqb record "ht_node") (String.eqb field "next") then Some 8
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

Lemma sizeof_struct_hashtbl_495 :
  sizeof_front_end_type (FET_struct "hashtbl") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_struct_ht_node_455 :
  sizeof_front_end_type (FET_struct "ht_node") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_free_fn_454 :
  sizeof_front_end_type (FET_alias "ht_free_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_equal_fn_453 :
  sizeof_front_end_type (FET_alias "ht_equal_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_hash_fn_452 :
  sizeof_front_end_type (FET_alias "ht_hash_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_uint_451 :
  sizeof_front_end_type (FET_alias "uint") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_hashtbl_495 :
  sizeof_front_end_type (FET_alias "hashtbl") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_ht_node_455 :
  sizeof_front_end_type (FET_alias "ht_node") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_hashtbl_hash_501 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "hash" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_hash_501 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "hash" = COT_base (FET_alias "ht_hash_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_hash_501 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "hash")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_equal_500 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "equal" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_equal_500 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "equal" = COT_base (FET_alias "ht_equal_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_equal_500 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "equal")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_key_free_499 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "key_free" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_key_free_499 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "key_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_key_free_499 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "key_free")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_value_free_498 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "value_free" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_value_free_498 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "value_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_value_free_498 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "value_free")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_capacity_497 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "capacity" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_capacity_497 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "capacity" = COT_base (FET_alias "uint").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_capacity_497 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "capacity")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_bucks_496 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "bucks" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_bucks_496 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "bucks" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_bucks_496 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "bucks")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_key_458 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_key_458 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "key" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_key_458 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_val_457 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "val" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_val_457 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "val" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_val_457 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "val")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_next_456 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_next_456 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_next_456 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_hash_495_501 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "hash" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_hash_495_501 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "hash" = COT_base (FET_alias "ht_hash_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_hash_495_501 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "hash")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_equal_495_500 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "equal" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_equal_495_500 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "equal" = COT_base (FET_alias "ht_equal_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_equal_495_500 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "equal")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_key_free_495_499 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "key_free" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_key_free_495_499 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "key_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_key_free_495_499 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "key_free")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_value_free_495_498 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "value_free" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_value_free_495_498 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "value_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_value_free_495_498 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "value_free")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_capacity_495_497 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "capacity" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_capacity_495_497 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "capacity" = COT_base (FET_alias "uint").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_capacity_495_497 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "capacity")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_bucks_495_496 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "bucks" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_bucks_495_496 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "bucks" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_bucks_495_496 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "bucks")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_key_455_458 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_key_455_458 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "key" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_key_455_458 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_val_455_457 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "val" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_val_455_457 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "val" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_val_455_457 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "val")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_next_455_456 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_next_455_456 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_next_455_456 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayouthashtbl : @RecordLayouthashtbl ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutht_node : @RecordLayoutht_node ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.hash_table.hash_table_h_program.RecordPredicates(Rules).
End RecordPredicates.
