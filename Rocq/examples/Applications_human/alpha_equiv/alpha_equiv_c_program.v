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
Require Export SimpleC.EE.Applications_human.alpha_equiv.ast_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "imply_prop" then Some 8
    else if String.eqb name "solve_res" then Some 8
    else if String.eqb name "var_sub_list" then Some 8
    else if String.eqb name "var_sub" then Some 8
    else if String.eqb name "term_list" then Some 8
    else if String.eqb name "anonymous ast struct 3" then Some 12
    else if String.eqb name "anonymous ast struct 2" then Some 8
    else if String.eqb name "anonymous ast struct 1" then Some 8
    else if String.eqb name "term" then Some 16
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    if String.eqb name "anonymous ast union 2" then Some 4
    else if String.eqb name "anonymous ast union 1" then Some 12
    else None.

  Definition sizeof_enum_type (name : string) : option Z :=
    if String.eqb name "term_type" then Some 4
    else if String.eqb name "quant_type" then Some 4
    else if String.eqb name "const_type" then Some 4
    else None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "imply_prop" then Some 8
    else if String.eqb name "solve_res" then Some 8
    else if String.eqb name "res_type" then Some 4
    else if String.eqb name "var_sub_list" then Some 8
    else if String.eqb name "var_sub" then Some 8
    else if String.eqb name "term_list" then Some 8
    else if String.eqb name "term" then Some 16
    else if String.eqb name "term_type" then Some 4
    else if String.eqb name "quant_type" then Some 4
    else if String.eqb name "const_type" then Some 4
    else if String.eqb name "bool" then Some 4
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "imply_prop") (String.eqb field "assum") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "imply_prop") (String.eqb field "concl") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solve_res") (String.eqb field "type") then Some (COT_base (FET_alias "res_type"))
        else if andb (String.eqb record "solve_res") (String.eqb field "d") then Some (COT_base (FET_union "anonymous ast union 2"))
        else if andb (String.eqb record "var_sub_list") (String.eqb field "cur") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub") (String.eqb field "var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub") (String.eqb field "sub_term") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "term_list") (String.eqb field "element") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "term_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "type") then Some (COT_base (FET_alias "quant_type"))
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "body") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "left") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "right") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "type") then Some (COT_base (FET_alias "const_type"))
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "content") then Some (COT_base FET_int)
        else if andb (String.eqb record "term") (String.eqb field "type") then Some (COT_base (FET_alias "term_type"))
        else if andb (String.eqb record "term") (String.eqb field "content") then Some (COT_base (FET_union "anonymous ast union 1"))
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous ast union 2") (String.eqb field "ans") then Some (COT_base (FET_alias "bool"))
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "list") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Const") then Some (COT_base (FET_struct "anonymous ast struct 1"))
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Apply") then Some (COT_base (FET_struct "anonymous ast struct 2"))
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Quant") then Some (COT_base (FET_struct "anonymous ast struct 3"))
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "imply_prop") (String.eqb field "assum") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "imply_prop") (String.eqb field "concl") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "solve_res") (String.eqb field "type") then Some (COT_base (FET_alias "res_type"))
        else if andb (String.eqb record "solve_res") (String.eqb field "d") then Some (COT_base (FET_union "anonymous ast union 2"))
        else if andb (String.eqb record "var_sub_list") (String.eqb field "cur") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub") (String.eqb field "var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "var_sub") (String.eqb field "sub_term") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "term_list") (String.eqb field "element") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "term_list") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "term") (String.eqb field "type") then Some (COT_base (FET_alias "term_type"))
        else if andb (String.eqb record "term") (String.eqb field "content") then Some (COT_base (FET_union "anonymous ast union 1"))
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "type") then Some (COT_base (FET_alias "quant_type"))
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "body") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "left") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "right") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "type") then Some (COT_base (FET_alias "const_type"))
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "content") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "ans") then Some (COT_base (FET_alias "bool"))
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "list") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Var") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Const") then Some (COT_base (FET_struct "anonymous ast struct 1"))
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Apply") then Some (COT_base (FET_struct "anonymous ast struct 2"))
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Quant") then Some (COT_base (FET_struct "anonymous ast struct 3"))
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "imply_prop") (String.eqb field "assum") then Some 0
        else if andb (String.eqb record "imply_prop") (String.eqb field "concl") then Some 4
        else if andb (String.eqb record "solve_res") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "solve_res") (String.eqb field "d") then Some 4
        else if andb (String.eqb record "var_sub_list") (String.eqb field "cur") then Some 0
        else if andb (String.eqb record "var_sub_list") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "var_sub") (String.eqb field "var") then Some 0
        else if andb (String.eqb record "var_sub") (String.eqb field "sub_term") then Some 4
        else if andb (String.eqb record "term_list") (String.eqb field "element") then Some 0
        else if andb (String.eqb record "term_list") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "var") then Some 4
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "body") then Some 8
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "left") then Some 0
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "right") then Some 4
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "content") then Some 4
        else if andb (String.eqb record "term") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "term") (String.eqb field "content") then Some 4
        else None
    | COT_base (FET_union record) =>
        if andb (String.eqb record "anonymous ast union 2") (String.eqb field "ans") then Some 0
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "list") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Var") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Const") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Apply") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Quant") then Some 0
        else None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "imply_prop") (String.eqb field "assum") then Some 0
        else if andb (String.eqb record "imply_prop") (String.eqb field "concl") then Some 4
        else if andb (String.eqb record "solve_res") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "solve_res") (String.eqb field "d") then Some 4
        else if andb (String.eqb record "var_sub_list") (String.eqb field "cur") then Some 0
        else if andb (String.eqb record "var_sub_list") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "var_sub") (String.eqb field "var") then Some 0
        else if andb (String.eqb record "var_sub") (String.eqb field "sub_term") then Some 4
        else if andb (String.eqb record "term_list") (String.eqb field "element") then Some 0
        else if andb (String.eqb record "term_list") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "term") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "term") (String.eqb field "content") then Some 4
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "var") then Some 4
        else if andb (String.eqb record "anonymous ast struct 3") (String.eqb field "body") then Some 8
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "left") then Some 0
        else if andb (String.eqb record "anonymous ast struct 2") (String.eqb field "right") then Some 4
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "type") then Some 0
        else if andb (String.eqb record "anonymous ast struct 1") (String.eqb field "content") then Some 4
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "ans") then Some 0
        else if andb (String.eqb record "anonymous ast union 2") (String.eqb field "list") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Var") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Const") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Apply") then Some 0
        else if andb (String.eqb record "anonymous ast union 1") (String.eqb field "Quant") then Some 0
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

Lemma sizeof_struct_imply_prop_898 :
  sizeof_front_end_type (FET_struct "imply_prop") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_solve_res_822 :
  sizeof_front_end_type (FET_struct "solve_res") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_var_sub_list_780 :
  sizeof_front_end_type (FET_struct "var_sub_list") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_var_sub_742 :
  sizeof_front_end_type (FET_struct "var_sub") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_term_list_704 :
  sizeof_front_end_type (FET_struct "term_list") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_ast_struct_3_581 :
  sizeof_front_end_type (FET_struct "anonymous ast struct 3") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_ast_struct_2_544 :
  sizeof_front_end_type (FET_struct "anonymous ast struct 2") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_anonymous_ast_struct_1_507 :
  sizeof_front_end_type (FET_struct "anonymous ast struct 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_term_506 :
  sizeof_front_end_type (FET_struct "term") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_ast_union_2_823 :
  sizeof_front_end_type (FET_union "anonymous ast union 2") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_union_anonymous_ast_union_1_621 :
  sizeof_front_end_type (FET_union "anonymous ast union 1") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_enum_term_type_500 :
  sizeof_front_end_type (FET_enum "term_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_quant_type_496 :
  sizeof_front_end_type (FET_enum "quant_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_enum_const_type_486 :
  sizeof_front_end_type (FET_enum "const_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_imply_prop_935 :
  sizeof_front_end_type (FET_alias "imply_prop") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_solve_res_897 :
  sizeof_front_end_type (FET_alias "solve_res") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_res_type_821 :
  sizeof_front_end_type (FET_alias "res_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_var_sub_list_817 :
  sizeof_front_end_type (FET_alias "var_sub_list") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_var_sub_779 :
  sizeof_front_end_type (FET_alias "var_sub") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_term_list_741 :
  sizeof_front_end_type (FET_alias "term_list") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_term_703 :
  sizeof_front_end_type (FET_alias "term") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_term_type_505 :
  sizeof_front_end_type (FET_alias "term_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_quant_type_499 :
  sizeof_front_end_type (FET_alias "quant_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_const_type_495 :
  sizeof_front_end_type (FET_alias "const_type") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_bool_485 :
  sizeof_front_end_type (FET_alias "bool") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_imply_prop_assum_900 : forall base,
  field_address base (COT_base (FET_struct "imply_prop")) "assum" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_imply_prop_assum_900 :
  CNotation.field_type (COT_base (FET_struct "imply_prop")) "assum" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_imply_prop_assum_900 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "imply_prop")) "assum")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_imply_prop_concl_899 : forall base,
  field_address base (COT_base (FET_struct "imply_prop")) "concl" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_imply_prop_concl_899 :
  CNotation.field_type (COT_base (FET_struct "imply_prop")) "concl" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_imply_prop_concl_899 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "imply_prop")) "concl")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solve_res_type_862 : forall base,
  field_address base (COT_base (FET_struct "solve_res")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solve_res_type_862 :
  CNotation.field_type (COT_base (FET_struct "solve_res")) "type" = COT_base (FET_alias "res_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solve_res_type_862 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solve_res")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_solve_res_d_861 : forall base,
  field_address base (COT_base (FET_struct "solve_res")) "d" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_solve_res_d_861 :
  CNotation.field_type (COT_base (FET_struct "solve_res")) "d" = COT_base (FET_union "anonymous ast union 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_solve_res_d_861 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "solve_res")) "d")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_sub_list_cur_782 : forall base,
  field_address base (COT_base (FET_struct "var_sub_list")) "cur" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_sub_list_cur_782 :
  CNotation.field_type (COT_base (FET_struct "var_sub_list")) "cur" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_sub_list_cur_782 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_sub_list")) "cur")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_sub_list_next_781 : forall base,
  field_address base (COT_base (FET_struct "var_sub_list")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_sub_list_next_781 :
  CNotation.field_type (COT_base (FET_struct "var_sub_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_sub_list_next_781 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_sub_list")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_sub_var_744 : forall base,
  field_address base (COT_base (FET_struct "var_sub")) "var" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_sub_var_744 :
  CNotation.field_type (COT_base (FET_struct "var_sub")) "var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_sub_var_744 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_sub")) "var")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_var_sub_sub_term_743 : forall base,
  field_address base (COT_base (FET_struct "var_sub")) "sub_term" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_var_sub_sub_term_743 :
  CNotation.field_type (COT_base (FET_struct "var_sub")) "sub_term" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_var_sub_sub_term_743 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "var_sub")) "sub_term")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_term_list_element_706 : forall base,
  field_address base (COT_base (FET_struct "term_list")) "element" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_term_list_element_706 :
  CNotation.field_type (COT_base (FET_struct "term_list")) "element" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_term_list_element_706 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "term_list")) "element")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_term_list_next_705 : forall base,
  field_address base (COT_base (FET_struct "term_list")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_term_list_next_705 :
  CNotation.field_type (COT_base (FET_struct "term_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_term_list_next_705 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "term_list")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_3_type_584 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 3")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_3_type_584 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 3")) "type" = COT_base (FET_alias "quant_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_3_type_584 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 3")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_3_var_583 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 3")) "var" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_3_var_583 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 3")) "var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_3_var_583 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 3")) "var")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_3_body_582 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 3")) "body" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_3_body_582 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 3")) "body" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_3_body_582 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 3")) "body")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_2_left_546 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 2")) "left" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_2_left_546 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 2")) "left" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_2_left_546 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 2")) "left")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_2_right_545 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 2")) "right" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_2_right_545 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 2")) "right" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_2_right_545 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 2")) "right")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_1_type_509 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 1")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_1_type_509 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 1")) "type" = COT_base (FET_alias "const_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_1_type_509 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 1")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_ast_struct_1_content_508 : forall base,
  field_address base (COT_base (FET_struct "anonymous ast struct 1")) "content" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_ast_struct_1_content_508 :
  CNotation.field_type (COT_base (FET_struct "anonymous ast struct 1")) "content" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_ast_struct_1_content_508 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous ast struct 1")) "content")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_term_type_668 : forall base,
  field_address base (COT_base (FET_struct "term")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_term_type_668 :
  CNotation.field_type (COT_base (FET_struct "term")) "type" = COT_base (FET_alias "term_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_term_type_668 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "term")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_term_content_667 : forall base,
  field_address base (COT_base (FET_struct "term")) "content" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_term_content_667 :
  CNotation.field_type (COT_base (FET_struct "term")) "content" = COT_base (FET_union "anonymous ast union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_term_content_667 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "term")) "content")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_2_ans_825 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 2")) "ans" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_2_ans_825 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 2")) "ans" = COT_base (FET_alias "bool").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_2_ans_825 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 2")) "ans")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_2_list_824 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 2")) "list" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_2_list_824 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 2")) "list" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_2_list_824 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 2")) "list")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_1_Var_625 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 1")) "Var" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_1_Var_625 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 1")) "Var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_1_Var_625 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 1")) "Var")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_1_Const_624 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 1")) "Const" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_1_Const_624 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 1")) "Const" = COT_base (FET_struct "anonymous ast struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_1_Const_624 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 1")) "Const")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_1_Apply_623 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 1")) "Apply" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_1_Apply_623 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 1")) "Apply" = COT_base (FET_struct "anonymous ast struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_1_Apply_623 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 1")) "Apply")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_union_anonymous_ast_union_1_Quant_622 : forall base,
  field_address base (COT_base (FET_union "anonymous ast union 1")) "Quant" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_union_anonymous_ast_union_1_Quant_622 :
  CNotation.field_type (COT_base (FET_union "anonymous ast union 1")) "Quant" = COT_base (FET_struct "anonymous ast struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_union_anonymous_ast_union_1_Quant_622 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_union "anonymous ast union 1")) "Quant")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_imply_prop_assum_935_900 : forall base,
  field_address base (COT_base (FET_alias "imply_prop")) "assum" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_imply_prop_assum_935_900 :
  CNotation.field_type (COT_base (FET_alias "imply_prop")) "assum" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_imply_prop_assum_935_900 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "imply_prop")) "assum")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_imply_prop_concl_935_899 : forall base,
  field_address base (COT_base (FET_alias "imply_prop")) "concl" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_imply_prop_concl_935_899 :
  CNotation.field_type (COT_base (FET_alias "imply_prop")) "concl" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_imply_prop_concl_935_899 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "imply_prop")) "concl")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solve_res_type_897_862 : forall base,
  field_address base (COT_base (FET_alias "solve_res")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solve_res_type_897_862 :
  CNotation.field_type (COT_base (FET_alias "solve_res")) "type" = COT_base (FET_alias "res_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solve_res_type_897_862 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solve_res")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_solve_res_d_897_861 : forall base,
  field_address base (COT_base (FET_alias "solve_res")) "d" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_solve_res_d_897_861 :
  CNotation.field_type (COT_base (FET_alias "solve_res")) "d" = COT_base (FET_union "anonymous ast union 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_solve_res_d_897_861 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "solve_res")) "d")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_sub_list_cur_817_782 : forall base,
  field_address base (COT_base (FET_alias "var_sub_list")) "cur" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_sub_list_cur_817_782 :
  CNotation.field_type (COT_base (FET_alias "var_sub_list")) "cur" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_sub_list_cur_817_782 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_sub_list")) "cur")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_sub_list_next_817_781 : forall base,
  field_address base (COT_base (FET_alias "var_sub_list")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_sub_list_next_817_781 :
  CNotation.field_type (COT_base (FET_alias "var_sub_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_sub_list_next_817_781 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_sub_list")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_sub_var_779_744 : forall base,
  field_address base (COT_base (FET_alias "var_sub")) "var" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_sub_var_779_744 :
  CNotation.field_type (COT_base (FET_alias "var_sub")) "var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_sub_var_779_744 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_sub")) "var")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_var_sub_sub_term_779_743 : forall base,
  field_address base (COT_base (FET_alias "var_sub")) "sub_term" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_var_sub_sub_term_779_743 :
  CNotation.field_type (COT_base (FET_alias "var_sub")) "sub_term" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_var_sub_sub_term_779_743 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "var_sub")) "sub_term")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_term_list_element_741_706 : forall base,
  field_address base (COT_base (FET_alias "term_list")) "element" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_term_list_element_741_706 :
  CNotation.field_type (COT_base (FET_alias "term_list")) "element" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_term_list_element_741_706 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "term_list")) "element")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_term_list_next_741_705 : forall base,
  field_address base (COT_base (FET_alias "term_list")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_term_list_next_741_705 :
  CNotation.field_type (COT_base (FET_alias "term_list")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_term_list_next_741_705 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "term_list")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_term_type_703_668 : forall base,
  field_address base (COT_base (FET_alias "term")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_term_type_703_668 :
  CNotation.field_type (COT_base (FET_alias "term")) "type" = COT_base (FET_alias "term_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_term_type_703_668 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "term")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_term_content_703_667 : forall base,
  field_address base (COT_base (FET_alias "term")) "content" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_term_content_703_667 :
  CNotation.field_type (COT_base (FET_alias "term")) "content" = COT_base (FET_union "anonymous ast union 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_term_content_703_667 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "term")) "content")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_3_type_581_584 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 3")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_3_type_581_584 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 3")) "type" = COT_base (FET_alias "quant_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_3_type_581_584 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 3")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_3_var_581_583 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 3")) "var" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_3_var_581_583 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 3")) "var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_3_var_581_583 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 3")) "var")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_3_body_581_582 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 3")) "body" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_3_body_581_582 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 3")) "body" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_3_body_581_582 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 3")) "body")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_2_left_544_546 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 2")) "left" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_2_left_544_546 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 2")) "left" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_2_left_544_546 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 2")) "left")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_2_right_544_545 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 2")) "right" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_2_right_544_545 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 2")) "right" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_2_right_544_545 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 2")) "right")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_1_type_507_509 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 1")) "type" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_1_type_507_509 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 1")) "type" = COT_base (FET_alias "const_type").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_1_type_507_509 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 1")) "type")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_ast_struct_1_content_507_508 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast struct 1")) "content" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_ast_struct_1_content_507_508 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast struct 1")) "content" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_ast_struct_1_content_507_508 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast struct 1")) "content")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_2_ans_823_825 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 2")) "ans" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_2_ans_823_825 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 2")) "ans" = COT_base (FET_alias "bool").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_2_ans_823_825 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 2")) "ans")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_2_list_823_824 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 2")) "list" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_2_list_823_824 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 2")) "list" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_2_list_823_824 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 2")) "list")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_1_Var_621_625 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 1")) "Var" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_1_Var_621_625 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 1")) "Var" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_1_Var_621_625 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 1")) "Var")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_1_Const_621_624 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 1")) "Const" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_1_Const_621_624 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 1")) "Const" = COT_base (FET_struct "anonymous ast struct 1").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_1_Const_621_624 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 1")) "Const")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_1_Apply_621_623 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 1")) "Apply" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_1_Apply_621_623 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 1")) "Apply" = COT_base (FET_struct "anonymous ast struct 2").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_1_Apply_621_623 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 1")) "Apply")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_union_tag_anonymous_ast_union_1_Quant_621_622 : forall base,
  field_address base (COT_base (FET_alias "anonymous ast union 1")) "Quant" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_union_tag_anonymous_ast_union_1_Quant_621_622 :
  CNotation.field_type (COT_base (FET_alias "anonymous ast union 1")) "Quant" = COT_base (FET_struct "anonymous ast struct 3").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_union_tag_anonymous_ast_union_1_Quant_621_622 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous ast union 1")) "Quant")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

#[export] Instance program_RecordLayoutimply_prop : @RecordLayoutimply_prop ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutsolve_res : @RecordLayoutsolve_res ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutvar_sub : @RecordLayoutvar_sub ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutterm_list : @RecordLayoutterm_list ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.

#[export] Instance program_RecordLayoutterm : @RecordLayoutterm ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Defined.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program.RecordPredicates(Rules).
End RecordPredicates.
