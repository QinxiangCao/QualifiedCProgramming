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
    if String.eqb name "anonymous P046_1082C_multi_subject_competition struct 1" then Some 8
    else None.

  Definition sizeof_union_type (name : string) : option Z :=
    None.

  Definition sizeof_enum_type (name : string) : option Z :=
    None.

  Definition sizeof_alias_type (name : string) : option Z :=
    if String.eqb name "Candidate" then Some 8
    else if String.eqb name "size_t" then Some 4
    else if String.eqb name "__uint128_t" then Some 16
    else if String.eqb name "__int128_t" then Some 16
    else None.

  Definition field_type (record_type : c_object_type) (field : string) : option c_object_type :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "subject") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "skill") then Some (COT_base FET_int)
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "Candidate") (String.eqb field "subject") then Some (COT_base FET_int)
        else if andb (String.eqb record "Candidate") (String.eqb field "skill") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "subject") then Some (COT_base FET_int)
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "skill") then Some (COT_base FET_int)
        else None
    | _ => None
    end.

  Definition field_offset (record_type : c_object_type) (field : string) : option Z :=
    match record_type with
    | COT_base (FET_struct record) =>
        if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "subject") then Some 0
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "skill") then Some 4
        else None
    | COT_base (FET_union record) =>
        None
    | COT_base (FET_alias record) =>
        if andb (String.eqb record "Candidate") (String.eqb field "subject") then Some 0
        else if andb (String.eqb record "Candidate") (String.eqb field "skill") then Some 4
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "subject") then Some 0
        else if andb (String.eqb record "anonymous P046_1082C_multi_subject_competition struct 1") (String.eqb field "skill") then Some 4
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

Lemma sizeof_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_422 :
  sizeof_front_end_type (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_Candidate_459 :
  sizeof_front_end_type (FET_alias "Candidate") = 8.
Proof. reflexivity. Qed.

Lemma sizeof_alias_size_t_421 :
  sizeof_front_end_type (FET_alias "size_t") = 4.
Proof. reflexivity. Qed.

Lemma sizeof_alias___uint128_t_420 :
  sizeof_front_end_type (FET_alias "__uint128_t") = 16.
Proof. reflexivity. Qed.

Lemma sizeof_alias___int128_t_419 :
  sizeof_front_end_type (FET_alias "__int128_t") = 16.
Proof. reflexivity. Qed.

Lemma field_address_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_424 : forall base,
  field_address base (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_424 :
  CNotation.field_type (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_424 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_423 : forall base,
  field_address base (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_423 :
  CNotation.field_type (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_Candidate_subject_459_424 : forall base,
  field_address base (COT_base (FET_alias "Candidate")) "subject" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_Candidate_subject_459_424 :
  CNotation.field_type (COT_base (FET_alias "Candidate")) "subject" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_Candidate_subject_459_424 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "Candidate")) "subject")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_Candidate_skill_459_423 : forall base,
  field_address base (COT_base (FET_alias "Candidate")) "skill" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_Candidate_skill_459_423 :
  CNotation.field_type (COT_base (FET_alias "Candidate")) "skill" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_Candidate_skill_459_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "Candidate")) "skill")) = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_422_424 : forall base,
  field_address base (COT_base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_422_424 :
  CNotation.field_type (COT_base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_subject_422_424 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "subject")) = base + 0.
Proof. intros; reflexivity. Qed.

Lemma field_address_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_422_423 : forall base,
  field_address base (COT_base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = base + 4.
Proof. intros; reflexivity. Qed.

Lemma field_type_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_422_423 :
  CNotation.field_type (COT_base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = COT_base FET_int.
Proof. reflexivity. Qed.

Lemma eval_addr_expr_alias_struct_tag_anonymous_P046_1082C_multi_subject_competition_struct_1_skill_422_423 : forall base,
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const base (FET_alias "anonymous P046_1082C_multi_subject_competition struct 1")) "skill")) = base + 4.
Proof. intros; reflexivity. Qed.

End ProgramLayoutFacts.

Class RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 `{CEnv} {arch : PointerModel} : Prop := {
  RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_sizeof : sizeof_front_end_type_opt (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1") = Some 8;
  RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_type_subject : field_type_opt (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = Some (COT_base FET_int);
  RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_address_subject : forall x, field_address_opt x (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = Some (x + 0);
  RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_type_skill : field_type_opt (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = Some (COT_base FET_int);
  RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_address_skill : forall x, field_address_opt x (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = Some (x + 4)
}.

Section RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1Facts.
Context {recordCEnv : CEnv} {arch : PointerModel} {recordLayout : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 recordCEnv arch}.
Lemma record_eval_addr_expr_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_subject (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject")) = x + 0.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "subject" = x + 0).
  unfold field_address. rewrite (@RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_address_subject recordCEnv arch recordLayout x). reflexivity.
Qed.

Lemma record_eval_addr_expr_struct_anonymous_P046_1082C_multi_subject_competition_struct_1_skill (x : Z) :
  @eval_addr_expr recordCEnv arch (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill")) = x + 4.
Proof.
  change (field_address x (COT_base (FET_struct "anonymous P046_1082C_multi_subject_competition struct 1")) "skill" = x + 4).
  unfold field_address. rewrite (@RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1_address_skill recordCEnv arch recordLayout x). reflexivity.
Qed.

End RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1Facts.

#[export] Instance program_RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 : @RecordLayoutAnonymous_P046_1082C_multi_subject_competition_S1 ProgramCEnv ProgramArch.pointer_model.
Proof. constructor; try (intros; reflexivity); typeclasses eauto. Qed.


Module RecordPredicates (Rules : CStoreRulesSig ProgramArch ProgramEndian).
Import Rules.
Module RecordArrays.
  Include ArrayLibSig ProgramArch ProgramEndian Rules Rules Rules.
End RecordArrays.
Import RecordArrays.
End RecordPredicates.
