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
    if String.eqb name "anonymous eval struct 4" then Some 8
    else if String.eqb name "anonymous eval struct 3" then Some 12
    else if String.eqb name "anonymous eval struct 2" then Some 4
    else if String.eqb name "anonymous eval struct 1" then Some 4
    else if String.eqb name "expr" then Some 16
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    if String.eqb name "anonymous eval union 1" then Some 12
    else None.

  Definition sizeof_enum_type (name : string) : option Z :=
    if String.eqb name "ExprType" then Some 4
    else if String.eqb name "UnOpType" then Some 4
    else if String.eqb name "BinOpType" then Some 4
    else None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "expr" then Some 16
    else if String.eqb name "ExprType" then Some 4
    else if String.eqb name "UnOpType" then Some 4
    else if String.eqb name "BinOpType" then Some 4
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "op") then Some (COT_base (FET_enum "UnOpType"))
        else if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "arg") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "op") then Some (COT_base (FET_enum "BinOpType"))
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "left") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "right") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 2") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous eval struct 1") (String.eqb field "value") then Some (COT_base FET_int)
        else if andb (String.eqb record "expr") (String.eqb field "t") then Some (COT_base (FET_enum "ExprType"))
        else if andb (String.eqb record "expr") (String.eqb field "d") then Some (COT_base (FET_union "anonymous eval union 1"))
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous eval union 1") (String.eqb field "CONST") then Some (COT_base (FET_struct "anonymous eval struct 1"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "VAR") then Some (COT_base (FET_struct "anonymous eval struct 2"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "BINOP") then Some (COT_base (FET_struct "anonymous eval struct 3"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "UNOP") then Some (COT_base (FET_struct "anonymous eval struct 4"))
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "op") then Some (COT_base (FET_enum "UnOpType"))
        else if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "arg") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "op") then Some (COT_base (FET_enum "BinOpType"))
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "left") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "right") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous eval struct 2") (String.eqb field "name") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous eval struct 1") (String.eqb field "value") then Some (COT_base FET_int)
        else if andb (String.eqb record "expr") (String.eqb field "t") then Some (COT_base (FET_enum "ExprType"))
        else if andb (String.eqb record "expr") (String.eqb field "d") then Some (COT_base (FET_union "anonymous eval union 1"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "CONST") then Some (COT_base (FET_struct "anonymous eval struct 1"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "VAR") then Some (COT_base (FET_struct "anonymous eval struct 2"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "BINOP") then Some (COT_base (FET_struct "anonymous eval struct 3"))
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "UNOP") then Some (COT_base (FET_struct "anonymous eval struct 4"))
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "arg") then Some 4
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "left") then Some 4
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "right") then Some 8
        else if andb (String.eqb record "anonymous eval struct 2") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous eval struct 1") (String.eqb field "value") then Some 0
        else if andb (String.eqb record "expr") (String.eqb field "t") then Some 0
        else if andb (String.eqb record "expr") (String.eqb field "d") then Some 4
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous eval union 1") (String.eqb field "CONST") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "VAR") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "BINOP") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "UNOP") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous eval struct 4") (String.eqb field "arg") then Some 4
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "op") then Some 0
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "left") then Some 4
        else if andb (String.eqb record "anonymous eval struct 3") (String.eqb field "right") then Some 8
        else if andb (String.eqb record "anonymous eval struct 2") (String.eqb field "name") then Some 0
        else if andb (String.eqb record "anonymous eval struct 1") (String.eqb field "value") then Some 0
        else if andb (String.eqb record "expr") (String.eqb field "t") then Some 0
        else if andb (String.eqb record "expr") (String.eqb field "d") then Some 4
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "CONST") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "VAR") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "BINOP") then Some 0
        else if andb (String.eqb record "anonymous eval union 1") (String.eqb field "UNOP") then Some 0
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

Lemma sizeof_struct_anonymous_eval_struct_4_568 :
  sizeof_front_end_type (FET_struct "anonymous eval struct 4") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_eval_struct_3_528 :
  sizeof_front_end_type (FET_struct "anonymous eval struct 3") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_eval_struct_2_494 :
  sizeof_front_end_type (FET_struct "anonymous eval struct 2") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_eval_struct_1_460 :
  sizeof_front_end_type (FET_struct "anonymous eval struct 1") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_struct_expr_459 :
  sizeof_front_end_type (FET_struct "expr") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_eval_union_1_605 :
  sizeof_front_end_type (FET_union "anonymous eval union 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_enum_ExprType_454 :
  sizeof_front_end_type (FET_enum "ExprType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_UnOpType_451 :
  sizeof_front_end_type (FET_enum "UnOpType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_BinOpType_437 :
  sizeof_front_end_type (FET_enum "BinOpType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_expr_459 :
  sizeof_front_end_type (FET_alias "expr") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_enum_tag_ExprType_454 :
  sizeof_front_end_type (FET_alias "ExprType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_enum_tag_UnOpType_451 :
  sizeof_front_end_type (FET_alias "UnOpType") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_enum_tag_BinOpType_437 :
  sizeof_front_end_type (FET_alias "BinOpType") = 4.
Proof. reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_4_op_570 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 4")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_4_op_570 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 4")) "op" = COT_base (FET_enum "UnOpType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_4_op_570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 4")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_4_arg_569 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 4")) "arg" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_4_arg_569 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 4")) "arg" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_4_arg_569 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 4")) "arg")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_3_op_531 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 3")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_3_op_531 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 3")) "op" = COT_base (FET_enum "BinOpType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_3_op_531 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 3")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_3_left_530 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 3")) "left" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_3_left_530 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 3")) "left" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_3_left_530 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 3")) "left")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_3_right_529 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 3")) "right" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_3_right_529 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 3")) "right" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_3_right_529 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 3")) "right")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_2_name_495 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 2")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_2_name_495 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 2")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_2_name_495 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 2")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_eval_struct_1_value_461 : forall base,
  field_address base (COT_base (FET_struct "anonymous eval struct 1")) "value" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_eval_struct_1_value_461 :
  CNotation.field_type (COT_base (FET_struct "anonymous eval struct 1")) "value" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_eval_struct_1_value_461 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous eval struct 1")) "value")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_expr_t_652 : forall base,
  field_address base (COT_base (FET_struct "expr")) "t" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_expr_t_652 :
  CNotation.field_type (COT_base (FET_struct "expr")) "t" = COT_base (FET_enum "ExprType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_expr_t_652 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "expr")) "t")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_expr_d_651 : forall base,
  field_address base (COT_base (FET_struct "expr")) "d" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_expr_d_651 :
  CNotation.field_type (COT_base (FET_struct "expr")) "d" = COT_base (FET_union "anonymous eval union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_expr_d_651 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "expr")) "d")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_eval_union_1_CONST_609 : forall base,
  field_address base (COT_base (FET_union "anonymous eval union 1")) "CONST" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_eval_union_1_CONST_609 :
  CNotation.field_type (COT_base (FET_union "anonymous eval union 1")) "CONST" = COT_base (FET_struct "anonymous eval struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_eval_union_1_CONST_609 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous eval union 1")) "CONST")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_eval_union_1_VAR_608 : forall base,
  field_address base (COT_base (FET_union "anonymous eval union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_eval_union_1_VAR_608 :
  CNotation.field_type (COT_base (FET_union "anonymous eval union 1")) "VAR" = COT_base (FET_struct "anonymous eval struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_eval_union_1_VAR_608 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous eval union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_eval_union_1_BINOP_607 : forall base,
  field_address base (COT_base (FET_union "anonymous eval union 1")) "BINOP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_eval_union_1_BINOP_607 :
  CNotation.field_type (COT_base (FET_union "anonymous eval union 1")) "BINOP" = COT_base (FET_struct "anonymous eval struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_eval_union_1_BINOP_607 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous eval union 1")) "BINOP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_eval_union_1_UNOP_606 : forall base,
  field_address base (COT_base (FET_union "anonymous eval union 1")) "UNOP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_eval_union_1_UNOP_606 :
  CNotation.field_type (COT_base (FET_union "anonymous eval union 1")) "UNOP" = COT_base (FET_struct "anonymous eval struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_eval_union_1_UNOP_606 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous eval union 1")) "UNOP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_4_op_568_570 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 4")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_4_op_568_570 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 4")) "op" = COT_base (FET_enum "UnOpType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_4_op_568_570 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 4")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_4_arg_568_569 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 4")) "arg" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_4_arg_568_569 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 4")) "arg" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_4_arg_568_569 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 4")) "arg")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_3_op_528_531 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 3")) "op" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_3_op_528_531 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 3")) "op" = COT_base (FET_enum "BinOpType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_op_528_531 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 3")) "op")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_3_left_528_530 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 3")) "left" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_3_left_528_530 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 3")) "left" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_left_528_530 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 3")) "left")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_3_right_528_529 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 3")) "right" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_3_right_528_529 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 3")) "right" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_right_528_529 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 3")) "right")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_2_name_494_495 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 2")) "name" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_2_name_494_495 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 2")) "name" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_2_name_494_495 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 2")) "name")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_eval_struct_1_value_460_461 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval struct 1")) "value" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_eval_struct_1_value_460_461 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval struct 1")) "value" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_eval_struct_1_value_460_461 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval struct 1")) "value")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_expr_t_459_652 : forall base,
  field_address base (COT_base (FET_alias "expr")) "t" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_expr_t_459_652 :
  CNotation.field_type (COT_base (FET_alias "expr")) "t" = COT_base (FET_enum "ExprType").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_expr_t_459_652 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "expr")) "t")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_expr_d_459_651 : forall base,
  field_address base (COT_base (FET_alias "expr")) "d" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_expr_d_459_651 :
  CNotation.field_type (COT_base (FET_alias "expr")) "d" = COT_base (FET_union "anonymous eval union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_expr_d_459_651 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "expr")) "d")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_eval_union_1_CONST_605_609 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval union 1")) "CONST" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_eval_union_1_CONST_605_609 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval union 1")) "CONST" = COT_base (FET_struct "anonymous eval struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_eval_union_1_CONST_605_609 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval union 1")) "CONST")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_eval_union_1_VAR_605_608 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval union 1")) "VAR" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_eval_union_1_VAR_605_608 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval union 1")) "VAR" = COT_base (FET_struct "anonymous eval struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_eval_union_1_VAR_605_608 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval union 1")) "VAR")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_eval_union_1_BINOP_605_607 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval union 1")) "BINOP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_eval_union_1_BINOP_605_607 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval union 1")) "BINOP" = COT_base (FET_struct "anonymous eval struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_eval_union_1_BINOP_605_607 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval union 1")) "BINOP")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_eval_union_1_UNOP_605_606 : forall base,
  field_address base (COT_base (FET_alias "anonymous eval union 1")) "UNOP" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_eval_union_1_UNOP_605_606 :
  CNotation.field_type (COT_base (FET_alias "anonymous eval union 1")) "UNOP" = COT_base (FET_struct "anonymous eval struct 4").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_eval_union_1_UNOP_605_606 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous eval union 1")) "UNOP")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutAnonymous_eval_S4 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_eval_S4_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous eval struct 4") = Some 8;
  RecordLayoutAnonymous_eval_S4_type_op : field_type_opt (COT_base (FET_struct "anonymous eval struct 4")) "op" = Some (COT_base (FET_enum "UnOpType"));
  RecordLayoutAnonymous_eval_S4_address_op : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 4")) "op" = Some (x + 0);
  RecordLayoutAnonymous_eval_S4_type_arg : field_type_opt (COT_base (FET_struct "anonymous eval struct 4")) "arg" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_eval_S4_address_arg : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 4")) "arg" = Some (x + 4)
}.

Section RecordLayoutAnonymous_eval_S4Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_eval_S4 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_eval_struct_4_op (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "op")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 4")) "op" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S4_address_op recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_eval_struct_4_arg (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "arg")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 4")) "arg" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S4_address_arg recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_eval_S4Facts.

#[export] Instance program_RecordLayoutAnonymous_eval_S4 : @RecordLayoutAnonymous_eval_S4 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_eval_S3 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_eval_S3_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous eval struct 3") = Some 12;
  RecordLayoutAnonymous_eval_S3_type_op : field_type_opt (COT_base (FET_struct "anonymous eval struct 3")) "op" = Some (COT_base (FET_enum "BinOpType"));
  RecordLayoutAnonymous_eval_S3_address_op : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 3")) "op" = Some (x + 0);
  RecordLayoutAnonymous_eval_S3_type_left : field_type_opt (COT_base (FET_struct "anonymous eval struct 3")) "left" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_eval_S3_address_left : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 3")) "left" = Some (x + 4);
  RecordLayoutAnonymous_eval_S3_type_right : field_type_opt (COT_base (FET_struct "anonymous eval struct 3")) "right" = Some (COT_base FET_ptr);
  RecordLayoutAnonymous_eval_S3_address_right : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 3")) "right" = Some (x + 8)
}.

Section RecordLayoutAnonymous_eval_S3Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_eval_S3 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_eval_struct_3_op (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "op")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 3")) "op" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S3_address_op recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_eval_struct_3_left (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "left")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 3")) "left" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S3_address_left recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_eval_struct_3_right (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "right")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 3")) "right" = x + 8).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S3_address_right recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_eval_S3Facts.

#[export] Instance program_RecordLayoutAnonymous_eval_S3 : @RecordLayoutAnonymous_eval_S3 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_eval_S2 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_eval_S2_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous eval struct 2") = Some 4;
  RecordLayoutAnonymous_eval_S2_type_name : field_type_opt (COT_base (FET_struct "anonymous eval struct 2")) "name" = Some (COT_base FET_int);
  RecordLayoutAnonymous_eval_S2_address_name : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 2")) "name" = Some (x + 0)
}.

Section RecordLayoutAnonymous_eval_S2Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_eval_S2 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_eval_struct_2_name (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 2")) "name")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 2")) "name" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S2_address_name recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_eval_S2Facts.

#[export] Instance program_RecordLayoutAnonymous_eval_S2 : @RecordLayoutAnonymous_eval_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_eval_S1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_eval_S1_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous eval struct 1") = Some 4;
  RecordLayoutAnonymous_eval_S1_type_value : field_type_opt (COT_base (FET_struct "anonymous eval struct 1")) "value" = Some (COT_base FET_int);
  RecordLayoutAnonymous_eval_S1_address_value : forall x, field_address_opt x (COT_base (FET_struct "anonymous eval struct 1")) "value" = Some (x + 0)
}.

Section RecordLayoutAnonymous_eval_S1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_eval_S1 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_eval_struct_1_value (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 1")) "value")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous eval struct 1")) "value" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_S1_address_value recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_eval_S1Facts.

#[export] Instance program_RecordLayoutAnonymous_eval_S1 : @RecordLayoutAnonymous_eval_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutAnonymous_eval_U1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_eval_U1_sizeof : sizeof_front_end_type_opt (FET_union "anonymous eval union 1") = Some 12;
  RecordLayoutAnonymous_eval_U1_type_CONST : field_type_opt (COT_base (FET_union "anonymous eval union 1")) "CONST" = Some (COT_base (FET_struct "anonymous eval struct 1"));
  RecordLayoutAnonymous_eval_U1_address_CONST : forall x, field_address_opt x (COT_base (FET_union "anonymous eval union 1")) "CONST" = Some (x + 0);
  RecordLayoutAnonymous_eval_U1_type_VAR : field_type_opt (COT_base (FET_union "anonymous eval union 1")) "VAR" = Some (COT_base (FET_struct "anonymous eval struct 2"));
  RecordLayoutAnonymous_eval_U1_address_VAR : forall x, field_address_opt x (COT_base (FET_union "anonymous eval union 1")) "VAR" = Some (x + 0);
  RecordLayoutAnonymous_eval_U1_type_BINOP : field_type_opt (COT_base (FET_union "anonymous eval union 1")) "BINOP" = Some (COT_base (FET_struct "anonymous eval struct 3"));
  RecordLayoutAnonymous_eval_U1_address_BINOP : forall x, field_address_opt x (COT_base (FET_union "anonymous eval union 1")) "BINOP" = Some (x + 0);
  RecordLayoutAnonymous_eval_U1_type_UNOP : field_type_opt (COT_base (FET_union "anonymous eval union 1")) "UNOP" = Some (COT_base (FET_struct "anonymous eval struct 4"));
  RecordLayoutAnonymous_eval_U1_address_UNOP : forall x, field_address_opt x (COT_base (FET_union "anonymous eval union 1")) "UNOP" = Some (x + 0);
  RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S1 : RecordLayoutAnonymous_eval_S1;
  RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S2 : RecordLayoutAnonymous_eval_S2;
  RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S3 : RecordLayoutAnonymous_eval_S3;
  RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S4 : RecordLayoutAnonymous_eval_S4
}.

#[export] Existing Instance RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S1.
#[export] Existing Instance RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S2.
#[export] Existing Instance RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S3.
#[export] Existing Instance RecordLayoutAnonymous_eval_U1_dep_RecordLayoutAnonymous_eval_S4.
Section RecordLayoutAnonymous_eval_U1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_eval_U1 recordCEnv arch}.
Lemma record_eval_addr_expr_union_anonymous_eval_union_1_CONST (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "CONST")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous eval union 1")) "CONST" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_U1_address_CONST recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_eval_union_1_VAR (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "VAR")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous eval union 1")) "VAR" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_U1_address_VAR recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_eval_union_1_BINOP (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "BINOP")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous eval union 1")) "BINOP" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_U1_address_BINOP recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_union_anonymous_eval_union_1_UNOP (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "UNOP")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_union "anonymous eval union 1")) "UNOP" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_eval_U1_address_UNOP recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_eval_U1Facts.

#[export] Instance program_RecordLayoutAnonymous_eval_U1 : @RecordLayoutAnonymous_eval_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

Class RecordLayoutexpr `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutexpr_sizeof : sizeof_front_end_type_opt (FET_struct "expr") = Some 16;
  RecordLayoutexpr_type_t : field_type_opt (COT_base (FET_struct "expr")) "t" = Some (COT_base (FET_enum "ExprType"));
  RecordLayoutexpr_address_t : forall x, field_address_opt x (COT_base (FET_struct "expr")) "t" = Some (x + 0);
  RecordLayoutexpr_type_d : field_type_opt (COT_base (FET_struct "expr")) "d" = Some (COT_base (FET_union "anonymous eval union 1"));
  RecordLayoutexpr_address_d : forall x, field_address_opt x (COT_base (FET_struct "expr")) "d" = Some (x + 4);
  RecordLayoutexpr_dep_RecordLayoutAnonymous_eval_U1 : RecordLayoutAnonymous_eval_U1
}.

#[export] Existing Instance RecordLayoutexpr_dep_RecordLayoutAnonymous_eval_U1.
Section RecordLayoutexprFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutexpr recordCEnv arch}.
Lemma record_eval_addr_expr_struct_expr_t (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "t")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "expr")) "t" = x + 0).
  unfold field_address. rewrite (@RecordLayoutexpr_address_t recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_expr_d (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "d")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "expr")) "d" = x + 4).
  unfold field_address. rewrite (@RecordLayoutexpr_address_d recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutexprFacts.

#[export] Instance program_RecordLayoutexpr : @RecordLayoutexpr ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
End RecordPredicates.
