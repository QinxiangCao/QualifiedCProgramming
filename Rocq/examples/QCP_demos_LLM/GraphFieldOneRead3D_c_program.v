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
    if String.eqb name "GraphBox" then Some 96
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else if String.eqb name "GraphBox" then Some 96
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "GraphBox") (String.eqb field "graph") then Some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "GraphBox") (String.eqb field "graph") then Some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "GraphBox") (String.eqb field "graph") then Some 0
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "GraphBox") (String.eqb field "graph") then Some 0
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

Lemma sizeof_struct_GraphBox_425 :
  sizeof_front_end_type (FET_struct "GraphBox") = 96.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias_struct_tag_GraphBox_425 :
  sizeof_front_end_type (FET_alias "GraphBox") = 96.
Proof. reflexivity. Qed.

Lemma field_address_struct_GraphBox_graph_426 : forall base,
  field_address base (COT_base (FET_struct "GraphBox")) "graph" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_GraphBox_graph_426 :
  CNotation.field_type (COT_base (FET_struct "GraphBox")) "graph" = COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_GraphBox_graph_426 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "GraphBox")) "graph")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_GraphBox_graph_425_426 : forall base,
  field_address base (COT_base (FET_alias "GraphBox")) "graph" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_GraphBox_graph_425_426 :
  CNotation.field_type (COT_base (FET_alias "GraphBox")) "graph" = COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_GraphBox_graph_425_426 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "GraphBox")) "graph")) = base + 0.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutGraphBox `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutGraphBox_sizeof : sizeof_front_end_type_opt (FET_struct "GraphBox") = Some 96;
  RecordLayoutGraphBox_type_graph : field_type_opt (COT_base (FET_struct "GraphBox")) "graph" = Some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2);
  RecordLayoutGraphBox_address_graph : forall x, field_address_opt x (COT_base (FET_struct "GraphBox")) "graph" = Some (x + 0)
}.

Section RecordLayoutGraphBoxFacts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutGraphBox recordCEnv arch}.
Lemma record_eval_addr_expr_struct_GraphBox_graph (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "GraphBox")) "graph")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "GraphBox")) "graph" = x + 0).
  unfold field_address. rewrite (@RecordLayoutGraphBox_address_graph recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutGraphBoxFacts.

#[export] Instance program_RecordLayoutGraphBox : @RecordLayoutGraphBox ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
End RecordPredicates.
