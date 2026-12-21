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
Require Export SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program.
Module ProgramArch := Arch32.
#[local] Existing Instance ProgramArch.pointer_model.
Module ProgramEndian := BigEndian.

Module ProgramLayoutFragment <: CTypeLayoutFragmentSig.
  Definition sizeof_struct_type (name : string) : option Z :=
    if String.eqb name "mst_tree" then Some 12
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "mst_tree" then Some 12
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "mst_tree") (String.eqb field "ru") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "mst_tree") (String.eqb field "rv") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "mst_tree") (String.eqb field "rw") then Some (COT_base FET_ptr)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "mst_tree") (String.eqb field "ru") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "mst_tree") (String.eqb field "rv") then Some (COT_base FET_ptr)
        else if andb (String.eqb record "mst_tree") (String.eqb field "rw") then Some (COT_base FET_ptr)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "mst_tree") (String.eqb field "ru") then Some 0
        else if andb (String.eqb record "mst_tree") (String.eqb field "rv") then Some 4
        else if andb (String.eqb record "mst_tree") (String.eqb field "rw") then Some 8
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "mst_tree") (String.eqb field "ru") then Some 0
        else if andb (String.eqb record "mst_tree") (String.eqb field "rv") then Some 4
        else if andb (String.eqb record "mst_tree") (String.eqb field "rw") then Some 8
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

Lemma sizeof_struct_mst_tree_543 :
  sizeof_front_end_type (FET_struct "mst_tree") = 12.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_mst_tree_543 :
  sizeof_front_end_type (FET_alias "mst_tree") = 12.
Proof. reflexivity. Qed.

Lemma field_address_struct_mst_tree_ru_546 : forall base,
  field_address base (COT_base (FET_struct "mst_tree")) "ru" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_mst_tree_ru_546 :
  CNotation.field_type (COT_base (FET_struct "mst_tree")) "ru" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_mst_tree_ru_546 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "mst_tree")) "ru")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_mst_tree_rv_545 : forall base,
  field_address base (COT_base (FET_struct "mst_tree")) "rv" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_mst_tree_rv_545 :
  CNotation.field_type (COT_base (FET_struct "mst_tree")) "rv" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_mst_tree_rv_545 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "mst_tree")) "rv")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_mst_tree_rw_544 : forall base,
  field_address base (COT_base (FET_struct "mst_tree")) "rw" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_mst_tree_rw_544 :
  CNotation.field_type (COT_base (FET_struct "mst_tree")) "rw" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_mst_tree_rw_544 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "mst_tree")) "rw")) = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_mst_tree_ru_543_546 : forall base,
  field_address base (COT_base (FET_alias "mst_tree")) "ru" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_mst_tree_ru_543_546 :
  CNotation.field_type (COT_base (FET_alias "mst_tree")) "ru" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_mst_tree_ru_543_546 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "mst_tree")) "ru")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_mst_tree_rv_543_545 : forall base,
  field_address base (COT_base (FET_alias "mst_tree")) "rv" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_mst_tree_rv_543_545 :
  CNotation.field_type (COT_base (FET_alias "mst_tree")) "rv" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_mst_tree_rv_543_545 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "mst_tree")) "rv")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_mst_tree_rw_543_544 : forall base,
  field_address base (COT_base (FET_alias "mst_tree")) "rw" = base + 8.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_mst_tree_rw_543_544 :
  CNotation.field_type (COT_base (FET_alias "mst_tree")) "rw" = COT_base FET_ptr.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_mst_tree_rw_543_544 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "mst_tree")) "rw")) = base + 8.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutmst_tree `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutmst_tree_sizeof : sizeof_front_end_type_opt (FET_struct "mst_tree") = Some 12;
  RecordLayoutmst_tree_type_ru : field_type_opt (COT_base (FET_struct "mst_tree")) "ru" = Some (COT_base FET_ptr);
  RecordLayoutmst_tree_address_ru : forall x, field_address_opt x (COT_base (FET_struct "mst_tree")) "ru" = Some (x + 0);
  RecordLayoutmst_tree_type_rv : field_type_opt (COT_base (FET_struct "mst_tree")) "rv" = Some (COT_base FET_ptr);
  RecordLayoutmst_tree_address_rv : forall x, field_address_opt x (COT_base (FET_struct "mst_tree")) "rv" = Some (x + 4);
  RecordLayoutmst_tree_type_rw : field_type_opt (COT_base (FET_struct "mst_tree")) "rw" = Some (COT_base FET_ptr);
  RecordLayoutmst_tree_address_rw : forall x, field_address_opt x (COT_base (FET_struct "mst_tree")) "rw" = Some (x + 8)
}.

Section RecordLayoutmst_treeFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutmst_tree recordCEnv arch}.
Lemma record_eval_addr_expr_struct_mst_tree_ru (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "ru")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "mst_tree")) "ru" = x + 0).
  unfold field_address. rewrite (@RecordLayoutmst_tree_address_ru recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_mst_tree_rv (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rv")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "mst_tree")) "rv" = x + 4).
  unfold field_address. rewrite (@RecordLayoutmst_tree_address_rv recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_mst_tree_rw (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rw")) = x + 8.
Proof.
  change (field_address x (COT_base (FET_struct "mst_tree")) "rw" = x + 8).
  unfold field_address. rewrite (@RecordLayoutmst_tree_address_rw recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutmst_treeFacts.

#[export] Instance program_RecordLayoutmst_tree : @RecordLayoutmst_tree ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
Module Export HeaderPredicates0 := SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program.RecordPredicates(Rules).
End RecordPredicates.
