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
Require Export SimpleC.EE.Applications_human.gmp.fme.gmp_def_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "BoundPair" then Some 12
    else if String.eqb name "InequList" then Some 8
    else if String.eqb name "gmp_div_inverse" then Some 16
    else if String.eqb name "__mpz_struct" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "mpz_srcptr" then Some 4
    else if String.eqb name "mpz_ptr" then Some 4
    else if String.eqb name "mpz_t" then Some 12
    else if String.eqb name "__mpz_struct" then Some 12
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "BoundPair" then Some 12
    else if String.eqb name "InequList" then Some 8
    else if String.eqb name "gmp_div_inverse" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "BoundPair") (String.eqb field "upper") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "BoundPair") (String.eqb field "lower") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "BoundPair") (String.eqb field "remain") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "InequList") (String.eqb field "coef") then Some (COT_base (FET_alias "mpz_ptr"))
        else if andb (String.eqb record "InequList") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "shift") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d1") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d0") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "di") then Some (COT_base FET_uint)
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_alloc") then Some (COT_base FET_int)
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_d") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_alloc") then Some (COT_base FET_int)
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_size") then Some (COT_base FET_int)
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_d") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "BoundPair") (String.eqb field "upper") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "BoundPair") (String.eqb field "lower") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "BoundPair") (String.eqb field "remain") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "InequList") (String.eqb field "coef") then Some (COT_base (FET_alias "mpz_ptr"))
        else if andb (String.eqb record "InequList") (String.eqb field "next") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "shift") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d1") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d0") then Some (COT_base FET_uint)
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "di") then Some (COT_base FET_uint)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "BoundPair") (String.eqb field "upper") then Some 0
        else if andb (String.eqb record "BoundPair") (String.eqb field "lower") then Some 4
        else if andb (String.eqb record "BoundPair") (String.eqb field "remain") then Some 8
        else if andb (String.eqb record "InequList") (String.eqb field "coef") then Some 0
        else if andb (String.eqb record "InequList") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "shift") then Some 0
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d1") then Some 4
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d0") then Some 8
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "di") then Some 12
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_alloc") then Some 0
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_size") then Some 4
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_d") then Some 8
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_alloc") then Some 0
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_size") then Some 4
        else if andb (String.eqb record "__mpz_struct") (String.eqb field "_mp_d") then Some 8
        else if andb (String.eqb record "BoundPair") (String.eqb field "upper") then Some 0
        else if andb (String.eqb record "BoundPair") (String.eqb field "lower") then Some 4
        else if andb (String.eqb record "BoundPair") (String.eqb field "remain") then Some 8
        else if andb (String.eqb record "InequList") (String.eqb field "coef") then Some 0
        else if andb (String.eqb record "InequList") (String.eqb field "next") then Some 4
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "shift") then Some 0
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d1") then Some 4
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "d0") then Some 8
        else if andb (String.eqb record "gmp_div_inverse") (String.eqb field "di") then Some 12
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

Lemma sizeof_struct_BoundPair_645 :
  sizeof_front_end_type (FET_struct "BoundPair") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_struct_InequList_608 :
  sizeof_front_end_type (FET_struct "InequList") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_struct_gmp_div_inverse_510 :
  sizeof_front_end_type (FET_struct "gmp_div_inverse") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_struct___mpz_struct_464 :
  sizeof_front_end_type (FET_struct "__mpz_struct") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_mpz_srcptr_507 :
  sizeof_front_end_type (FET_alias "mpz_srcptr") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_mpz_ptr_506 :
  sizeof_front_end_type (FET_alias "mpz_ptr") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias_mpz_t_505 :
  sizeof_front_end_type (FET_alias "mpz_t") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias___mpz_struct_504 :
  sizeof_front_end_type (FET_alias "__mpz_struct") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_BoundPair_645 :
  sizeof_front_end_type (FET_alias "BoundPair") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_InequList_608 :
  sizeof_front_end_type (FET_alias "InequList") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_gmp_div_inverse_510 :
  sizeof_front_end_type (FET_alias "gmp_div_inverse") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_BoundPair_upper_648 : forall base,
  field_address base (COT_base (FET_struct "BoundPair")) "upper" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_BoundPair_upper_648 :
  CNotation.field_type (COT_base (FET_struct "BoundPair")) "upper" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_BoundPair_upper_648 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "BoundPair")) "upper")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_BoundPair_lower_647 : forall base,
  field_address base (COT_base (FET_struct "BoundPair")) "lower" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_BoundPair_lower_647 :
  CNotation.field_type (COT_base (FET_struct "BoundPair")) "lower" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_BoundPair_lower_647 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "BoundPair")) "lower")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_BoundPair_remain_646 : forall base,
  field_address base (COT_base (FET_struct "BoundPair")) "remain" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_BoundPair_remain_646 :
  CNotation.field_type (COT_base (FET_struct "BoundPair")) "remain" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_BoundPair_remain_646 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "BoundPair")) "remain")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_InequList_coef_610 : forall base,
  field_address base (COT_base (FET_struct "InequList")) "coef" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_InequList_coef_610 :
  CNotation.field_type (COT_base (FET_struct "InequList")) "coef" = COT_base (FET_alias "mpz_ptr").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_InequList_coef_610 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "InequList")) "coef")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_InequList_next_609 : forall base,
  field_address base (COT_base (FET_struct "InequList")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_InequList_next_609 :
  CNotation.field_type (COT_base (FET_struct "InequList")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_InequList_next_609 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "InequList")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_gmp_div_inverse_shift_514 : forall base,
  field_address base (COT_base (FET_struct "gmp_div_inverse")) "shift" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_gmp_div_inverse_shift_514 :
  CNotation.field_type (COT_base (FET_struct "gmp_div_inverse")) "shift" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_gmp_div_inverse_shift_514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "gmp_div_inverse")) "shift")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_gmp_div_inverse_d1_513 : forall base,
  field_address base (COT_base (FET_struct "gmp_div_inverse")) "d1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_gmp_div_inverse_d1_513 :
  CNotation.field_type (COT_base (FET_struct "gmp_div_inverse")) "d1" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_gmp_div_inverse_d1_513 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "gmp_div_inverse")) "d1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_gmp_div_inverse_d0_512 : forall base,
  field_address base (COT_base (FET_struct "gmp_div_inverse")) "d0" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_gmp_div_inverse_d0_512 :
  CNotation.field_type (COT_base (FET_struct "gmp_div_inverse")) "d0" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_gmp_div_inverse_d0_512 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "gmp_div_inverse")) "d0")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_gmp_div_inverse_di_511 : forall base,
  field_address base (COT_base (FET_struct "gmp_div_inverse")) "di" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_gmp_div_inverse_di_511 :
  CNotation.field_type (COT_base (FET_struct "gmp_div_inverse")) "di" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_gmp_div_inverse_di_511 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "gmp_div_inverse")) "di")) = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct___mpz_struct__mp_alloc_467 : forall base,
  field_address base (COT_base (FET_struct "__mpz_struct")) "_mp_alloc" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct___mpz_struct__mp_alloc_467 :
  CNotation.field_type (COT_base (FET_struct "__mpz_struct")) "_mp_alloc" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct___mpz_struct__mp_alloc_467 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "__mpz_struct")) "_mp_alloc")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct___mpz_struct__mp_size_466 : forall base,
  field_address base (COT_base (FET_struct "__mpz_struct")) "_mp_size" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct___mpz_struct__mp_size_466 :
  CNotation.field_type (COT_base (FET_struct "__mpz_struct")) "_mp_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct___mpz_struct__mp_size_466 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "__mpz_struct")) "_mp_size")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct___mpz_struct__mp_d_465 : forall base,
  field_address base (COT_base (FET_struct "__mpz_struct")) "_mp_d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct___mpz_struct__mp_d_465 :
  CNotation.field_type (COT_base (FET_struct "__mpz_struct")) "_mp_d" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct___mpz_struct__mp_d_465 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "__mpz_struct")) "_mp_d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias___mpz_struct__mp_alloc_504_467 : forall base,
  field_address base (COT_base (FET_alias "__mpz_struct")) "_mp_alloc" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias___mpz_struct__mp_alloc_504_467 :
  CNotation.field_type (COT_base (FET_alias "__mpz_struct")) "_mp_alloc" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias___mpz_struct__mp_alloc_504_467 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "__mpz_struct")) "_mp_alloc")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias___mpz_struct__mp_size_504_466 : forall base,
  field_address base (COT_base (FET_alias "__mpz_struct")) "_mp_size" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias___mpz_struct__mp_size_504_466 :
  CNotation.field_type (COT_base (FET_alias "__mpz_struct")) "_mp_size" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias___mpz_struct__mp_size_504_466 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "__mpz_struct")) "_mp_size")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias___mpz_struct__mp_d_504_465 : forall base,
  field_address base (COT_base (FET_alias "__mpz_struct")) "_mp_d" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias___mpz_struct__mp_d_504_465 :
  CNotation.field_type (COT_base (FET_alias "__mpz_struct")) "_mp_d" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias___mpz_struct__mp_d_504_465 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "__mpz_struct")) "_mp_d")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_BoundPair_upper_645_648 : forall base,
  field_address base (COT_base (FET_alias "BoundPair")) "upper" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_BoundPair_upper_645_648 :
  CNotation.field_type (COT_base (FET_alias "BoundPair")) "upper" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_BoundPair_upper_645_648 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "BoundPair")) "upper")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_BoundPair_lower_645_647 : forall base,
  field_address base (COT_base (FET_alias "BoundPair")) "lower" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_BoundPair_lower_645_647 :
  CNotation.field_type (COT_base (FET_alias "BoundPair")) "lower" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_BoundPair_lower_645_647 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "BoundPair")) "lower")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_BoundPair_remain_645_646 : forall base,
  field_address base (COT_base (FET_alias "BoundPair")) "remain" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_BoundPair_remain_645_646 :
  CNotation.field_type (COT_base (FET_alias "BoundPair")) "remain" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_BoundPair_remain_645_646 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "BoundPair")) "remain")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_InequList_coef_608_610 : forall base,
  field_address base (COT_base (FET_alias "InequList")) "coef" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_InequList_coef_608_610 :
  CNotation.field_type (COT_base (FET_alias "InequList")) "coef" = COT_base (FET_alias "mpz_ptr").
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_InequList_coef_608_610 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "InequList")) "coef")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_InequList_next_608_609 : forall base,
  field_address base (COT_base (FET_alias "InequList")) "next" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_InequList_next_608_609 :
  CNotation.field_type (COT_base (FET_alias "InequList")) "next" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_InequList_next_608_609 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "InequList")) "next")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_gmp_div_inverse_shift_510_514 : forall base,
  field_address base (COT_base (FET_alias "gmp_div_inverse")) "shift" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_gmp_div_inverse_shift_510_514 :
  CNotation.field_type (COT_base (FET_alias "gmp_div_inverse")) "shift" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_gmp_div_inverse_shift_510_514 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "gmp_div_inverse")) "shift")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_gmp_div_inverse_d1_510_513 : forall base,
  field_address base (COT_base (FET_alias "gmp_div_inverse")) "d1" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_gmp_div_inverse_d1_510_513 :
  CNotation.field_type (COT_base (FET_alias "gmp_div_inverse")) "d1" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_gmp_div_inverse_d1_510_513 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "gmp_div_inverse")) "d1")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_gmp_div_inverse_d0_510_512 : forall base,
  field_address base (COT_base (FET_alias "gmp_div_inverse")) "d0" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_gmp_div_inverse_d0_510_512 :
  CNotation.field_type (COT_base (FET_alias "gmp_div_inverse")) "d0" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_gmp_div_inverse_d0_510_512 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "gmp_div_inverse")) "d0")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_gmp_div_inverse_di_510_511 : forall base,
  field_address base (COT_base (FET_alias "gmp_div_inverse")) "di" = base + 12.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_gmp_div_inverse_di_510_511 :
  CNotation.field_type (COT_base (FET_alias "gmp_div_inverse")) "di" = COT_base FET_uint.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_gmp_div_inverse_di_510_511 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "gmp_div_inverse")) "di")) = base + 12.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutBoundPair `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutBoundPair_sizeof : sizeof_front_end_type_opt (FET_struct "BoundPair") = Some 12;
  RecordLayoutBoundPair_type_upper : field_type_opt (COT_base (FET_struct "BoundPair")) "upper" = Some (COT_base FET_ptr);
  RecordLayoutBoundPair_address_upper : forall x, field_address_opt x (COT_base (FET_struct "BoundPair")) "upper" = Some (x + 0);
  RecordLayoutBoundPair_type_lower : field_type_opt (COT_base (FET_struct "BoundPair")) "lower" = Some (COT_base FET_ptr);
  RecordLayoutBoundPair_address_lower : forall x, field_address_opt x (COT_base (FET_struct "BoundPair")) "lower" = Some (x + 4);
  RecordLayoutBoundPair_type_remain : field_type_opt (COT_base (FET_struct "BoundPair")) "remain" = Some (COT_base FET_ptr);
  RecordLayoutBoundPair_address_remain : forall x, field_address_opt x (COT_base (FET_struct "BoundPair")) "remain" = Some (x + 8)
}.

Section RecordLayoutBoundPairFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutBoundPair recordCEnv arch}.
Lemma record_eval_addr_expr_struct_BoundPair_upper (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "BoundPair")) "upper")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "BoundPair")) "upper" = x + 0).
  unfold field_address. rewrite (@RecordLayoutBoundPair_address_upper recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_BoundPair_lower (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "BoundPair")) "lower")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "BoundPair")) "lower" = x + 4).
  unfold field_address. rewrite (@RecordLayoutBoundPair_address_lower recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_BoundPair_remain (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "BoundPair")) "remain")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "BoundPair")) "remain" = x + 8).
  unfold field_address. rewrite (@RecordLayoutBoundPair_address_remain recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutBoundPairFacts.

#[export] Instance program_RecordLayoutBoundPair : @RecordLayoutBoundPair ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

Class RecordLayoutInequList `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutInequList_sizeof : sizeof_front_end_type_opt (FET_struct "InequList") = Some 8;
  RecordLayoutInequList_type_coef : field_type_opt (COT_base (FET_struct "InequList")) "coef" = Some (COT_base (FET_alias "mpz_ptr"));
  RecordLayoutInequList_address_coef : forall x, field_address_opt x (COT_base (FET_struct "InequList")) "coef" = Some (x + 0);
  RecordLayoutInequList_type_next : field_type_opt (COT_base (FET_struct "InequList")) "next" = Some (COT_base FET_ptr);
  RecordLayoutInequList_address_next : forall x, field_address_opt x (COT_base (FET_struct "InequList")) "next" = Some (x + 4)
}.

Section RecordLayoutInequListFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutInequList recordCEnv arch}.
Lemma record_eval_addr_expr_struct_InequList_coef (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "InequList")) "coef")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "InequList")) "coef" = x + 0).
  unfold field_address. rewrite (@RecordLayoutInequList_address_coef recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_InequList_next (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "InequList")) "next")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "InequList")) "next" = x + 4).
  unfold field_address. rewrite (@RecordLayoutInequList_address_next recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutInequListFacts.

#[export] Instance program_RecordLayoutInequList : @RecordLayoutInequList ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.

#[export] Instance program_RecordLayout__mpz_struct : @RecordLayout__mpz_struct ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.Applications_human.gmp.fme.gmp_def_h_program.RecordPredicates(Rules).
End RecordPredicates.
