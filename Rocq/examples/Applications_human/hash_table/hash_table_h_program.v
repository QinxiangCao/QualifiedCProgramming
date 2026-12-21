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
#[local] Existing Instance ProgramCEnv | 0.
#[local] Hint Resolve ProgramCEnv : typeclass_instances.

Local Open Scope sac_scope.

Section ProgramLayoutFacts.

Lemma addr_of_LE_var_not_zero : forall x,
  eval_addr_expr (RE_addr_of (LE_var x)) <> 0.
Proof. intros x H; discriminate H. Qed.

Lemma sizeof_struct_hashtbl_2 :
  sizeof_front_end_type (FET_struct "hashtbl") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_struct_ht_node_1 :
  sizeof_front_end_type (FET_struct "ht_node") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_free_fn_4 :
  sizeof_front_end_type (FET_alias "ht_free_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_equal_fn_3 :
  sizeof_front_end_type (FET_alias "ht_equal_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_ht_hash_fn_2 :
  sizeof_front_end_type (FET_alias "ht_hash_fn") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_uint_1 :
  sizeof_front_end_type (FET_alias "uint") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_hashtbl_2 :
  sizeof_front_end_type (FET_alias "hashtbl") = 24.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_ht_node_1 :
  sizeof_front_end_type (FET_alias "ht_node") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_hashtbl_hash_1 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "hash" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_hash_1 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "hash" = COT_base (FET_alias "ht_hash_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_hash_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "hash")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_equal_2 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "equal" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_equal_2 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "equal" = COT_base (FET_alias "ht_equal_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_equal_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "equal")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_key_free_3 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "key_free" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_key_free_3 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "key_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_key_free_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "key_free")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_value_free_4 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "value_free" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_value_free_4 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "value_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_value_free_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "value_free")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_capacity_5 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "capacity" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_capacity_5 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "capacity" = COT_base (FET_alias "uint").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_capacity_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "capacity")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_hashtbl_bucks_6 : forall base,
  field_address base (COT_base (FET_struct "hashtbl")) "bucks" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_hashtbl_bucks_6 :
  CNotation.field_type (COT_base (FET_struct "hashtbl")) "bucks" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_hashtbl_bucks_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "hashtbl")) "bucks")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_key_1 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_key_1 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "key" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_key_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_val_2 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "val" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_val_2 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "val" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_val_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "val")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_ht_node_next_3 : forall base,
  field_address base (COT_base (FET_struct "ht_node")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_ht_node_next_3 :
  CNotation.field_type (COT_base (FET_struct "ht_node")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_ht_node_next_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "ht_node")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_hash_2_1 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "hash" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_hash_2_1 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "hash" = COT_base (FET_alias "ht_hash_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_hash_2_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "hash")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_equal_2_2 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "equal" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_equal_2_2 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "equal" = COT_base (FET_alias "ht_equal_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_equal_2_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "equal")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_key_free_2_3 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "key_free" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_key_free_2_3 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "key_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_key_free_2_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "key_free")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_value_free_2_4 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "value_free" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_value_free_2_4 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "value_free" = COT_base (FET_alias "ht_free_fn").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_value_free_2_4 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "value_free")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_capacity_2_5 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "capacity" = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_capacity_2_5 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "capacity" = COT_base (FET_alias "uint").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_capacity_2_5 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "capacity")) = base + 16.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_hashtbl_bucks_2_6 : forall base,
  field_address base (COT_base (FET_alias "hashtbl")) "bucks" = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_hashtbl_bucks_2_6 :
  CNotation.field_type (COT_base (FET_alias "hashtbl")) "bucks" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_hashtbl_bucks_2_6 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "hashtbl")) "bucks")) = base + 20.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_key_1_1 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "key" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_key_1_1 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "key" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_key_1_1 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "key")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_val_1_2 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "val" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_val_1_2 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "val" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_val_1_2 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "val")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_ht_node_next_1_3 : forall base,
  field_address base (COT_base (FET_alias "ht_node")) "next" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_ht_node_next_1_3 :
  CNotation.field_type (COT_base (FET_alias "ht_node")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_ht_node_next_1_3 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "ht_node")) "next")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayouthashtbl `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayouthashtbl_sizeof : sizeof_front_end_type_opt (FET_struct "hashtbl") = Some 24;
  RecordLayouthashtbl_type_hash : field_type_opt (COT_base (FET_struct "hashtbl")) "hash" = Some (COT_base (FET_alias "ht_hash_fn"));
  RecordLayouthashtbl_address_hash : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "hash" = Some (x + 0);
  RecordLayouthashtbl_type_equal : field_type_opt (COT_base (FET_struct "hashtbl")) "equal" = Some (COT_base (FET_alias "ht_equal_fn"));
  RecordLayouthashtbl_address_equal : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "equal" = Some (x + 4);
  RecordLayouthashtbl_type_key_free : field_type_opt (COT_base (FET_struct "hashtbl")) "key_free" = Some (COT_base (FET_alias "ht_free_fn"));
  RecordLayouthashtbl_address_key_free : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "key_free" = Some (x + 8);
  RecordLayouthashtbl_type_value_free : field_type_opt (COT_base (FET_struct "hashtbl")) "value_free" = Some (COT_base (FET_alias "ht_free_fn"));
  RecordLayouthashtbl_address_value_free : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "value_free" = Some (x + 12);
  RecordLayouthashtbl_type_capacity : field_type_opt (COT_base (FET_struct "hashtbl")) "capacity" = Some (COT_base (FET_alias "uint"));
  RecordLayouthashtbl_address_capacity : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "capacity" = Some (x + 16);
  RecordLayouthashtbl_type_bucks : field_type_opt (COT_base (FET_struct "hashtbl")) "bucks" = Some (COT_base FET_ptr);
  RecordLayouthashtbl_address_bucks : forall x, field_address_opt x (COT_base (FET_struct "hashtbl")) "bucks" = Some (x + 20)
}.

Section RecordLayouthashtblFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayouthashtbl recordCEnv arch}.
Lemma record_eval_addr_expr_struct_hashtbl_hash (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "hash")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "hash" = x + 0).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_hash recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_hashtbl_equal (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "equal")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "equal" = x + 4).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_equal recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_hashtbl_key_free (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "key_free")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "key_free" = x + 8).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_key_free recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_hashtbl_value_free (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "value_free")) = x + 12.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "value_free" = x + 12).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_value_free recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_hashtbl_capacity (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "capacity")) = x + 16.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "capacity" = x + 16).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_capacity recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_hashtbl_bucks (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "hashtbl")) "bucks")) = x + 20.
Proof.
  change (field_address x (COT_base (FET_struct "hashtbl")) "bucks" = x + 20).
  unfold field_address. rewrite (@RecordLayouthashtbl_address_bucks recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayouthashtblFacts.

Record Recordhashtbl : Type := make_record_hashtbl {
  hashtbl_hash : Z;
  hashtbl_equal : Z;
  hashtbl_key_free : Z;
  hashtbl_value_free : Z;
  hashtbl_capacity : Z;
  hashtbl_bucks : Z
}.

Definition zero_record_hashtbl : Recordhashtbl :=
  make_record_hashtbl 0 0 0 0 0 0.

#[export] Instance program_RecordLayouthashtbl : @RecordLayouthashtbl ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutht_node `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutht_node_sizeof : sizeof_front_end_type_opt (FET_struct "ht_node") = Some 12;
  RecordLayoutht_node_type_key : field_type_opt (COT_base (FET_struct "ht_node")) "key" = Some (COT_base FET_ptr);
  RecordLayoutht_node_address_key : forall x, field_address_opt x (COT_base (FET_struct "ht_node")) "key" = Some (x + 0);
  RecordLayoutht_node_type_val : field_type_opt (COT_base (FET_struct "ht_node")) "val" = Some (COT_base FET_ptr);
  RecordLayoutht_node_address_val : forall x, field_address_opt x (COT_base (FET_struct "ht_node")) "val" = Some (x + 4);
  RecordLayoutht_node_type_next : field_type_opt (COT_base (FET_struct "ht_node")) "next" = Some (COT_base FET_ptr);
  RecordLayoutht_node_address_next : forall x, field_address_opt x (COT_base (FET_struct "ht_node")) "next" = Some (x + 8)
}.

Section RecordLayoutht_nodeFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutht_node recordCEnv arch}.
Lemma record_eval_addr_expr_struct_ht_node_key (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ht_node")) "key")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "ht_node")) "key" = x + 0).
  unfold field_address. rewrite (@RecordLayoutht_node_address_key recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_ht_node_val (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ht_node")) "val")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "ht_node")) "val" = x + 4).
  unfold field_address. rewrite (@RecordLayoutht_node_address_val recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_ht_node_next (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "ht_node")) "next")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "ht_node")) "next" = x + 8).
  unfold field_address. rewrite (@RecordLayoutht_node_address_next recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutht_nodeFacts.

Record Recordht_node : Type := make_record_ht_node {
  ht_node_key : Z;
  ht_node_val : Z;
  ht_node_next : Z
}.

Definition zero_record_ht_node : Recordht_node :=
  make_record_ht_node 0 0 0.

#[export] Instance program_RecordLayoutht_node : @RecordLayoutht_node ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance : Inhabited Recordhashtbl :=
  {| inhabitant := zero_record_hashtbl |}.

#[export] Instance : Inhabited Recordht_node :=
  {| inhabitant := zero_record_ht_node |}.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Section hashtblPredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayouthashtbl recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddinghashtbl (x : Z) : Assertion :=
  emp.

Lemma StructPaddinghashtbl_to_align : forall x,
  StructPaddinghashtbl x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddinghashtbl.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredhashtbl (x : Z) (v : Recordhashtbl) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "hash"))) # Ptr  |-> v.(hashtbl_hash)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "equal"))) # Ptr  |-> v.(hashtbl_equal)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "key_free"))) # Ptr  |-> v.(hashtbl_key_free)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "value_free"))) # Ptr  |-> v.(hashtbl_value_free)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "capacity"))) # UInt  |-> v.(hashtbl_capacity)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "bucks"))) # Ptr  |-> v.(hashtbl_bucks)) **
  (StructPaddinghashtbl x).

Definition UndefStructPredhashtbl (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "hash"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "equal"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "key_free"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "value_free"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "capacity"))) # UInt  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "hashtbl")) "bucks"))) # Ptr  |->_) **
  (StructPaddinghashtbl x).

Lemma store_Predhashtbl_to_undef : forall x v,
  StructPredhashtbl x v |-- UndefStructPredhashtbl x.
Proof.
  intros.
  unfold StructPredhashtbl, UndefStructPredhashtbl.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_uint_undef_store_uint.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Predhashtbl_to_align : forall x,
  UndefStructPredhashtbl x |-- store_align_n 24.
Proof.
  intros.
  unfold UndefStructPredhashtbl.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_uint_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddinghashtbl.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (4 * 1) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (nil))))))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_uint; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (4 * 1) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (nil))))))) with 24 by (simpl store_align_chunks_size; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_uint; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_Predhashtbl_to_align : forall x v,
  StructPredhashtbl x v |-- store_align_n 24.
Proof.
  intros.
  sep_apply store_Predhashtbl_to_undef.
  sep_apply undefstore_Predhashtbl_to_align.
  cancel.
Qed.

End hashtblPredicates.

Module StoreStructhashtblAsElement.
  Definition A := Recordhashtbl.
  Definition sizeA := 24.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayouthashtbl recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordhashtbl -> Assertion :=
    StructPredhashtbl.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredhashtbl.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predhashtbl_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predhashtbl_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predhashtbl_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructhashtblAsElement.

Lemma StoreStructhashtblAsElement_sizeA_eq : StoreStructhashtblAsElement.sizeA = 24.
Proof.
  unfold StoreStructhashtblAsElement.sizeA.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_uint; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module StructhashtblArray.
  Import StoreStructhashtblAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayouthashtbl recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructhashtblAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructhashtblAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructhashtblAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructhashtblAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructhashtblAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructhashtblAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructhashtblAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructhashtblAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructhashtblAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructhashtblAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructhashtblAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructhashtblAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructhashtblAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructhashtblAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredhashtbl (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredhashtbl (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredhashtbl base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredhashtbl base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredhashtbl (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredhashtbl (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredhashtbl (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredhashtbl (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredhashtbl (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredhashtbl (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredhashtbl (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredhashtbl (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredhashtbl (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredhashtbl (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredhashtbl x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredhashtbl x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredhashtbl x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredhashtbl (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredhashtbl (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredhashtbl (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredhashtbl (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredhashtbl (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredhashtbl (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredhashtbl (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredhashtbl (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredhashtbl (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredhashtbl (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructhashtblAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructhashtblAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructhashtblAsElement.cell StoreStructhashtblAsElement.undef_cell cell_laws). Qed.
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
End StructhashtblArray.

Section hashtblByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayouthashtbl recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predhashtbl_to_uchar_full : forall x,
  UndefStructPredhashtbl x |-- UCharArray.undef_full x 24.
Proof.
  intros. unfold UndefStructPredhashtbl, StructPaddinghashtbl.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_uint_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_uint; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_hashtbl_hash; try rewrite record_eval_addr_expr_struct_hashtbl_equal; try rewrite record_eval_addr_expr_struct_hashtbl_key_free; try rewrite record_eval_addr_expr_struct_hashtbl_value_free; try rewrite record_eval_addr_expr_struct_hashtbl_capacity; try rewrite record_eval_addr_expr_struct_hashtbl_bucks; try lia.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (nil)))))))).
  - cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
    try replace (((x + 8) + 4)) with (x + 12) by lia.
    try replace (((x + 12) + 4)) with (x + 16) by lia.
    try replace (((x + 16) + 4)) with (x + 20) by lia.
    cancel; entailer!.
  - eapply derivable1_trans.
    + apply union_uchar_chunks_to_full. repeat constructor; lia.
    + cbn [union_uchar_chunks_size]. entailer!.
Qed.

Lemma uchar_full_to_undefstore_Predhashtbl : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 24 |-- UndefStructPredhashtbl x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (nil)))))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (cons 4 (nil)))))))). repeat constructor; lia.
  - unfold UndefStructPredhashtbl, StructPaddinghashtbl. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_hashtbl_hash; try rewrite record_eval_addr_expr_struct_hashtbl_equal; try rewrite record_eval_addr_expr_struct_hashtbl_key_free; try rewrite record_eval_addr_expr_struct_hashtbl_value_free; try rewrite record_eval_addr_expr_struct_hashtbl_capacity; try rewrite record_eval_addr_expr_struct_hashtbl_bucks; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
    try replace (((x + 8) + 4)) with (x + 12) by lia.
    try replace (((x + 12) + 4)) with (x + 16) by lia.
    try replace (((x + 16) + 4)) with (x + 20) by lia.
  sep_apply (union_uchar_full_to_undef_ptr (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 12) ltac:(apply (union_aligned_add_stride 4 x 12); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_uint (x + 16) ltac:(apply (union_aligned_add_stride 4 x 16); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 20) ltac:(apply (union_aligned_add_stride 4 x 20); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End hashtblByteProofs.

Section ht_nodePredicates.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutht_node recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Definition StructPaddinght_node (x : Z) : Assertion :=
  emp.

Lemma StructPaddinght_node_to_align : forall x,
  StructPaddinght_node x |-- store_align_n 0.
Proof.
  intros. unfold StructPaddinght_node.
  unfold store_align_n. Exists nil.
  simpl. entailer!. constructor.
Qed.

Definition StructPredht_node (x : Z) (v : Recordht_node) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "key"))) # Ptr  |-> v.(ht_node_key)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "val"))) # Ptr  |-> v.(ht_node_val)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "next"))) # Ptr  |-> v.(ht_node_next)) **
  (StructPaddinght_node x).

Definition UndefStructPredht_node (x : Z) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "key"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "val"))) # Ptr  |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (x) (FET_struct "ht_node")) "next"))) # Ptr  |->_) **
  (StructPaddinght_node x).

Lemma store_Predht_node_to_undef : forall x v,
  StructPredht_node x v |-- UndefStructPredht_node x.
Proof.
  intros.
  unfold StructPredht_node, UndefStructPredht_node.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Predht_node_to_align : forall x,
  UndefStructPredht_node x |-- store_align_n 12.
Proof.
  intros.
  unfold UndefStructPredht_node.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  sep_apply undef_store_ptr_align.
  unfold StructPaddinght_node.
  elim_emp.
  eapply derivable1_trans with
    (y := store_align_chunks (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (nil)))).
  - repeat unfold store_align_chunks.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;     cancel.
  - eapply derivable1_trans.
    + apply store_align_chunks_merge.
    + replace (store_align_chunks_size (ptr_size_Z) (cons (ptr_size_Z) (cons (ptr_size_Z) (nil)))) with 12 by (simpl store_align_chunks_size; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; lia).
      entailer!.
Qed.

Lemma store_Predht_node_to_align : forall x v,
  StructPredht_node x v |-- store_align_n 12.
Proof.
  intros.
  sep_apply store_Predht_node_to_undef.
  sep_apply undefstore_Predht_node_to_align.
  cancel.
Qed.

End ht_nodePredicates.

Module StoreStructht_nodeAsElement.
  Definition A := Recordht_node.
  Definition sizeA := 12.
  Section GenericCell.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutht_node recordCEnv ProgramArch.pointer_model}.
  Definition cell : addr -> Recordht_node -> Assertion :=
    StructPredht_node.
  Definition undef_cell : addr -> Assertion :=
    UndefStructPredht_node.

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    unfold cell, undef_cell.
    sep_apply store_Predht_node_to_undef.
    cancel.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    sep_apply store_Predht_node_to_align.
    cancel.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    sep_apply undefstore_Predht_node_to_align.
    cancel.
  Qed.

  Lemma sizeA_valid : 0 < sizeA < Int.max_unsigned.
  Proof.
    unfold sizeA.
    replace Int.max_unsigned with 4294967295 by reflexivity.
    lia.
  Qed.

  End GenericCell.
End StoreStructht_nodeAsElement.

Lemma StoreStructht_nodeAsElement_sizeA_eq : StoreStructht_nodeAsElement.sizeA = 12.
Proof.
  unfold StoreStructht_nodeAsElement.sizeA.
try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl;   lia.
Qed.

Module Structht_nodeArray.
  Import StoreStructht_nodeAsElement.
  Section GenericArray.
  Context {recordCEnv : CEnv}.
  Existing Instance recordCEnv.
  Context {recordLayout : @RecordLayoutht_node recordCEnv ProgramArch.pointer_model}.
  Definition cell_laws : @GenericRecordArray.CellLaws A sizeA
    StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell :=
    {| GenericRecordArray.laws_cell_to_undef := StoreStructht_nodeAsElement.cell_to_undef;
       GenericRecordArray.laws_cell_to_align := StoreStructht_nodeAsElement.cell_to_align;
       GenericRecordArray.laws_undef_cell_to_align := StoreStructht_nodeAsElement.undef_cell_to_align |}.
  Definition index_addr := @GenericRecordArray.index_addr sizeA.
  Definition at_ := @GenericRecordArray.at_ A sizeA StoreStructht_nodeAsElement.cell.
  Definition undef_at := @GenericRecordArray.undef_at sizeA StoreStructht_nodeAsElement.undef_cell.
  Definition mixed_at := @GenericRecordArray.mixed_at A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell.
  Definition seg := @GenericRecordArray.seg A sizeA StoreStructht_nodeAsElement.cell.
  Definition missing_i := @GenericRecordArray.missing_i A sizeA StoreStructht_nodeAsElement.cell.
  Definition full := @GenericRecordArray.full A sizeA StoreStructht_nodeAsElement.cell.
  Definition undef_seg := @GenericRecordArray.undef_seg sizeA StoreStructht_nodeAsElement.undef_cell.
  Definition undef_missing_i := @GenericRecordArray.undef_missing_i sizeA StoreStructht_nodeAsElement.undef_cell.
  Definition undef_full := @GenericRecordArray.undef_full sizeA StoreStructht_nodeAsElement.undef_cell.
  Definition seg_shape := @GenericRecordArray.seg_shape A sizeA StoreStructht_nodeAsElement.cell.
  Definition missing_i_shape := @GenericRecordArray.missing_i_shape A sizeA StoreStructht_nodeAsElement.cell.
  Definition full_shape := @GenericRecordArray.full_shape A sizeA StoreStructht_nodeAsElement.cell.
  Definition mixed_seg := @GenericRecordArray.mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell.
  Definition mixed_missing_i := @GenericRecordArray.mixed_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell.
  Definition mixed_full := @GenericRecordArray.mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell.
  Lemma at_addr : forall base i a,
  at_ base i a --||-- StructPredht_node (base + i * sizeA) a.
  Proof. exact (@GenericRecordArray.at_addr A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_at_addr : forall base i,
  undef_at base i --||-- UndefStructPredht_node (base + i * sizeA).
  Proof. exact (@GenericRecordArray.undef_at_addr sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma at_zero : forall base a,
  at_ base 0 a --||-- StructPredht_node base a.
  Proof. exact (@GenericRecordArray.at_zero A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- UndefStructPredht_node base.
  Proof. exact (@GenericRecordArray.undef_at_zero sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- UndefStructPredht_node (x + lo * sizeA).
  Proof. exact (@GenericRecordArray.mixed_at_to_undef_at A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
  Proof. exact (@GenericRecordArray.at_shift A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
  Proof. exact (@GenericRecordArray.undef_at_shift sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
  Proof. exact (@GenericRecordArray.mixed_at_shift A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_length : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_length A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_Zlength : forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.seg_Zlength A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.seg_nil A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_single : forall x lo a,
  StructPredht_node (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.seg_single A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
  Proof. exact (@GenericRecordArray.mixed_seg_single A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_single : forall x lo,
  UndefStructPredht_node (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
  Proof. exact (@GenericRecordArray.undef_seg_single sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_single : forall x lo a,
  StructPredht_node (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
  Proof. exact (@GenericRecordArray.seg_shape_single A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_length : forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.full_length A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_Zlength : forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.full_Zlength A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_length : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_seg_Zlength : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_seg_Zlength A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_nil A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_full_length : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_length A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_full_Zlength : forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
  Proof. exact (@GenericRecordArray.mixed_full_Zlength A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_length : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_length A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_Zlength : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_Zlength A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_length : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_length A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_Zlength : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. exact (@GenericRecordArray.missing_i_Zlength A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_valid A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.mixed_seg_valid A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.undef_seg_valid sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
  Proof. exact (@GenericRecordArray.seg_shape_valid A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.seg_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
  Proof. exact (@GenericRecordArray.mixed_seg_empty A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.undef_seg_empty sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
  Proof. exact (@GenericRecordArray.seg_shape_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- StructPredht_node (x + lo * sizeA) a ** seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.seg_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||-- mixed_at x lo a ** mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_unfold A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- UndefStructPredht_node (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_seg_unfold sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, StructPredht_node (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.seg_shape_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
  Proof. exact (@GenericRecordArray.mixed_missing_i_empty A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
  Proof. exact (@GenericRecordArray.undef_missing_i_empty sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
  Proof. exact (@GenericRecordArray.missing_i_shape_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && StructPredht_node (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_unfold A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && UndefStructPredht_node (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_unfold sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, StructPredht_node (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.full_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
  Proof. exact (@GenericRecordArray.mixed_full_empty A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.undef_full_empty sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
  Proof. exact (@GenericRecordArray.full_shape_empty A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- StructPredht_node x a ** seg x 1 n l.
  Proof. exact (@GenericRecordArray.full_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
  Proof. exact (@GenericRecordArray.mixed_full_unfold A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- UndefStructPredht_node x ** undef_seg x 1 (n + 1).
  Proof. exact (@GenericRecordArray.undef_full_unfold A sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, StructPredht_node x a ** seg_shape x 1 (n + 1).
  Proof. exact (@GenericRecordArray.full_shape_unfold A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
  Proof. exact (@GenericRecordArray.full_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.undef_full_to_undef_seg sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
  Proof. exact (@GenericRecordArray.full_shape_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.seg_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
  Proof. exact (@GenericRecordArray.missing_i_to_mixed_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_seg_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.seg_shift A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
  Proof. exact (@GenericRecordArray.mixed_seg_shift A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.seg_0_shift A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_0_shift A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_shift sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_0_shift sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_shift A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_0_shift A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
  Proof. exact (@GenericRecordArray.seg_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
  Proof. exact (@GenericRecordArray.mixed_seg_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
  Proof. exact (@GenericRecordArray.mixed_full_to_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
  Proof. exact (@GenericRecordArray.full_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
  Proof. exact (@GenericRecordArray.undef_full_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_undef_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_to_undef_full sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_head A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_head A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_head sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_head A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.missing_i_to_seg_tail A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_mixed_seg_tail A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_undef_seg_tail sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
  Proof. exact (@GenericRecordArray.missing_i_shape_to_seg_shape_tail A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_undef_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
  Proof. exact (@GenericRecordArray.mixed_missing_i_to_undef_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
  Proof. exact (@GenericRecordArray.undef_missing_i_to_mixed_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
  Proof. exact (@GenericRecordArray.missing_i_to_missing_i_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_to_undef_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.mixed_seg_to_undef_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
  Proof. exact (@GenericRecordArray.mixed_full_to_undef_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
  Proof. exact (@GenericRecordArray.full_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
  Proof. exact (@GenericRecordArray.seg_shape_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
  Proof. exact (@GenericRecordArray.full_shape_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- StructPredht_node (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.seg_split_to_missing_i A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- StructPredht_node (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.full_split_to_missing_i A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma missing_i_merge_to_seg : forall x lo n m a (l: list A),
  lo <= n < m ->
  StructPredht_node (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_merge_to_full : forall x n m a (l: list A),
  0 <= n < m ->
  StructPredht_node (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.missing_i_merge_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_missing_i_merge_to_mixed_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_missing_i sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_missing_i sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_seg : forall x lo n m,
  lo <= n < m ->
  UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_seg sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_missing_i_merge_to_undef_full : forall x n m,
  0 <= n < m ->
  UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_missing_i_merge_to_undef_full sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n lo m.
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_undef_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- UndefStructPredht_node (x + n * sizeA) ** undef_missing_i x n 0 m.
  Proof. exact (@GenericRecordArray.mixed_full_split_to_undef_missing_i A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_seg : forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_missing_i_merge_to_undef_full : forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
  Proof. exact (@GenericRecordArray.mixed_missing_i_merge_to_undef_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, StructPredht_node (x + n * sizeA) a ** missing_i_shape x n lo m.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_missing_i_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, StructPredht_node (x + n * sizeA) a ** missing_i_shape x n 0 m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_missing_i_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_seg_shape : forall x lo n m a,
  lo <= n < m ->
  StructPredht_node (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_shape_merge_to_full_shape : forall x n m a,
  0 <= n < m ->
  StructPredht_node (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
  Proof. exact (@GenericRecordArray.missing_i_shape_merge_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.seg_split_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
  Proof. exact (@GenericRecordArray.undef_seg_split_to_undef_seg sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
  Proof. exact (@GenericRecordArray.seg_shape_split_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
  Proof. exact (@GenericRecordArray.mixed_seg_split_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.full_split_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
  Proof. exact (@GenericRecordArray.mixed_full_split_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_seg sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.undef_full_split_to_undef_full sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
  Proof. exact (@GenericRecordArray.full_shape_split_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
  Proof. exact (@GenericRecordArray.full_shape_split_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_seg A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_seg sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_seg_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.seg_merge_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_seg_merge_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.full_merge_to_full A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** StructPredht_node (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
  Proof. exact (@GenericRecordArray.full_snoc A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
  Proof. exact (@GenericRecordArray.missing_i_replace_same A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
  Proof. exact (@GenericRecordArray.mixed_full_merge_to_mixed_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.undef_seg_merge_to_undef_full sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
  Proof. exact (@GenericRecordArray.undef_full_merge_to_undef_full sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
  Proof. exact (@GenericRecordArray.seg_shape_merge_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
  Proof. exact (@GenericRecordArray.full_shape_merge_to_full_shape A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
  Proof. exact (@GenericRecordArray.seg_shape_to_undef_seg A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
  Proof. exact (@GenericRecordArray.full_shape_to_undef_full A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.undef_seg_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
  Proof. exact (@GenericRecordArray.seg_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.mixed_seg_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
  Proof. exact (@GenericRecordArray.seg_shape_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.mixed_full_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.undef_full_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
  Proof. exact (@GenericRecordArray.full_shape_to_align A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.undef_full_valid sizeA StoreStructht_nodeAsElement.undef_cell). Qed.
  Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
  Proof. exact (@GenericRecordArray.full_shape_valid A sizeA StoreStructht_nodeAsElement.cell). Qed.
  Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_seg_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_seg_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.seg_shape_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.mixed_full_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.undef_full_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
  Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
  Proof. exact (@GenericRecordArray.full_shape_length_range A sizeA StoreStructht_nodeAsElement.cell StoreStructht_nodeAsElement.undef_cell cell_laws). Qed.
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
End Structht_nodeArray.

Section ht_nodeByteProofs.
Context {recordCEnv : CEnv}.
Existing Instance recordCEnv.
Context {recordLayout : @RecordLayoutht_node recordCEnv ProgramArch.pointer_model}.
Existing Instance recordLayout.

Lemma undefstore_Predht_node_to_uchar_full : forall x,
  UndefStructPredht_node x |-- UCharArray.undef_full x 12.
Proof.
  intros. unfold UndefStructPredht_node, StructPaddinght_node.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  sep_apply union_undef_ptr_to_uchar_full.
  try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; try rewrite sizeof_ptr; try unfold ptr_size_Z, ProgramArch.ptr_size_Z, ProgramArch.ptr_size; simpl; try unfold Arch.ptr_size_Z, Arch.ptr_size; simpl; 
  try rewrite record_eval_addr_expr_struct_ht_node_key; try rewrite record_eval_addr_expr_struct_ht_node_val; try rewrite record_eval_addr_expr_struct_ht_node_next; try lia.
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

Lemma uchar_full_to_undefstore_Predht_node : forall x,
  aligned 4 x ->
  UCharArray.undef_full x 12 |-- UndefStructPredht_node x.
Proof.
  intros x Hx.
  eapply derivable1_trans with (y := union_uchar_chunks x (cons 4 (cons 4 (cons 4 (nil))))).
  - cbn [union_uchar_chunks_size].
    apply (union_uchar_full_to_chunks x (cons 4 (cons 4 (cons 4 (nil))))). repeat constructor; lia.
  - unfold UndefStructPredht_node, StructPaddinght_node. cbn [union_uchar_chunks].
    try rewrite UCharArray.undef_full_empty.
    try rewrite record_eval_addr_expr_struct_ht_node_key; try rewrite record_eval_addr_expr_struct_ht_node_val; try rewrite record_eval_addr_expr_struct_ht_node_next; try lia.
    try replace (x + 0) with x by lia.
    try replace ((x + 4)) with (x + 4) by lia.
    try replace (((x + 4) + 4)) with (x + 8) by lia.
  sep_apply (union_uchar_full_to_undef_ptr (x) ltac:(apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 4) ltac:(apply (union_aligned_add_stride 4 x 4); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
  sep_apply (union_uchar_full_to_undef_ptr (x + 8) ltac:(apply (union_aligned_add_stride 4 x 8); [lia | apply (union_aligned_weaken 4 4 x); [lia | lia | reflexivity | assumption] | reflexivity])).
    cbn. cancel; entailer!.
Qed.

End ht_nodeByteProofs.

End RecordPredicates.
