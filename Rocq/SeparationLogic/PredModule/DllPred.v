Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Permutation.
Require Import String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.SL.PredModule Require Import PredRulesSig.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope list.
Require Import String.
Local Open Scope string.

Module Type GenericDllPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian).

Local Open Scope sac_scope.

Fixpoint generic_dlistrep {A : Type}
  (store_data : addr -> A -> Assertion)
  (store_next store_prev : addr -> addr -> Assertion)
  (x prev: addr) (l: list A): Assertion :=
  match l with
    | nil     => “ x = NULL ” && emp
    | a :: l0 => “ x <> NULL ” &&
                 EX y: addr,
                   store_data x a **
                   store_next x y **
                   store_prev x prev **
                   generic_dlistrep store_data store_next store_prev y x l0
  end.

Fixpoint generic_dllseg {A : Type}
  (store_data : addr -> A -> Assertion)
  (store_next store_prev : addr -> addr -> Assertion)
  (x y px py: addr) (l: list A): Assertion :=
  match l with
    | nil     => “ x = y ” && “ px = py ” && emp
    | a :: l0 => “ x <> NULL ” &&
                 EX z: addr,
                   store_data x a **
                   store_next x z **
                   store_prev x px **
                   generic_dllseg store_data store_next store_prev z y x py l0
  end.

Definition generic_store_queue {A : Type}
  (store_data : addr -> A -> Assertion)
  (store_next store_prev : addr -> addr -> Assertion)
  (store_queue_head store_queue_tail : addr -> addr -> Assertion)
  (x: addr) (l: list A): Assertion :=
  EX h t: addr,
    store_queue_head x h **
    store_queue_tail x t **
    generic_dllseg store_data store_next store_prev h NULL NULL t l.

Lemma generic_dllseg_len1:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    (x px nx: addr) (a: A),
  x <> NULL ->
  store_data x a **
  store_next x nx **
  store_prev x px |--
  generic_dllseg store_data store_next store_prev x nx px x [a].
Proof.
  intros.
  simpl.
  Exists nx.
  entailer!.
Qed.

Lemma generic_dllseg_dllseg:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    (x y z px py pz: addr) l1 l2,
  generic_dllseg store_data store_next store_prev x y px py l1 **
  generic_dllseg store_data store_next store_prev y z py pz l2 |--
  generic_dllseg store_data store_next store_prev x z px pz (l1 ++ l2).
Proof.
  intros.
  revert x px; induction l1; simpl; intros.
  + Intros.
    subst.
    entailer!.
  + Intros u.
    Exists u.
    sep_apply IHl1.
    entailer!.
Qed.

Lemma generic_dllseg_head_zero:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l : list A),
  x = 0 ->
  generic_dllseg store_data store_next store_prev x y px py l |--
  “ y = 0 ” && “ px = py ” && “ l = nil ” && emp.
Proof.
  intros.
  destruct l; simpl.
  + entailer!.
  + Intros x0.
    tauto.
Qed.

Lemma generic_dllseg_head_neq:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l : list A),
  x <> y ->
  generic_dllseg store_data store_next store_prev x y px py l |--
  EX z a l0,
    “ l = a :: l0 ” &&
    store_data x a **
    store_next x z **
    store_prev x px **
    generic_dllseg store_data store_next store_prev z y x py l0.
Proof.
  intros.
  destruct l; simpl.
  + entailer!.
  + Intros z0.
    Exists z0 a l.
    entailer!.
Qed.

Lemma generic_dllseg_head_neq_destruct_tail_aux:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l : list A),
  generic_dllseg store_data store_next store_prev x y px py l |--
  “ x = y ” && “ px = py ” && “ l = nil ” && emp ||
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    generic_dllseg store_data store_next store_prev x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  revert x px; induction l; simpl; intros.
  + rewrite <- derivable1_orp_intros1.
    entailer!.
  + rewrite <- derivable1_orp_intros2.
    Intros z.
    sep_apply IHl.
    rewrite derivable1_wand_sepcon_adjoint.
    apply derivable1_orp_elim; rewrite <- derivable1_wand_sepcon_adjoint.
    - Intros.
      Exists px nil a.
      subst.
      simpl.
      entailer!.
    - Intros z0 l0 a0.
      Exists z0 (a :: l0) a0.
      sep_apply (generic_dllseg_len1 store_data store_next store_prev x); [ | tauto ].
      sep_apply (generic_dllseg_dllseg store_data store_next store_prev x).
      entailer!.
      subst.
      reflexivity.
Qed.

Lemma generic_dllseg_head_neq_destruct_tail:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l : list A),
  x <> y ->
  generic_dllseg store_data store_next store_prev x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    generic_dllseg store_data store_next store_prev x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  sep_apply (generic_dllseg_head_neq_destruct_tail_aux store_data store_next store_prev).
  apply derivable1_orp_elim.
  + Intros.
    tauto.
  + entailer!.
Qed.

Lemma generic_dllseg_head_neq_destruct_tail':
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l : list A),
  px <> py ->
  generic_dllseg store_data store_next store_prev x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    generic_dllseg store_data store_next store_prev x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  sep_apply (generic_dllseg_head_neq_destruct_tail_aux store_data store_next store_prev).
  apply derivable1_orp_elim.
  + Intros.
    tauto.
  + entailer!.
Qed.

Lemma generic_dll_zero :
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    (x prev : addr) (l : list A),
  x = NULL ->
  generic_dlistrep store_data store_next store_prev x prev l |-- “ l = nil ” && emp.
Proof.
  intros.
  destruct l.
  + entailer!.
  + simpl.
    Intros. Intros x0.
    entailer!.
Qed.

Lemma generic_dll_not_zero:
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x prev (l : list A),
  x <> NULL ->
  generic_dlistrep store_data store_next store_prev x prev l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      store_data x a **
      store_next x y **
      store_prev x prev **
      generic_dlistrep store_data store_next store_prev y x l0.
Proof.
  intros.
  destruct l.
  + simpl.
    Intros.
    tauto.
  + simpl. Intros.
    Intros y.
    Exists y a l.
    entailer!.
Qed.

Lemma generic_dllseg_dlistrep :
  forall {A : Type}
    (store_data : addr -> A -> Assertion)
    (store_next store_prev : addr -> addr -> Assertion)
    x y px py (l1 l2 : list A),
  generic_dllseg store_data store_next store_prev x y px py l1 **
  generic_dlistrep store_data store_next store_prev y py l2 |--
  generic_dlistrep store_data store_next store_prev x px (l1 ++ l2).
Proof.
  intros.
  revert x y px py l2.
  induction l1 ; simpl in * ; intros ; auto.
  - entailer!. subst. entailer!.
  - Intros z.
    Exists z. entailer!.
Qed.

End GenericDllPredSig.

Module Type DllCellSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian).

  Parameter elem_type : Type.
  Parameter store_data : addr -> elem_type -> Assertion.
  Parameter store_next : addr -> addr -> Assertion.
  Parameter store_prev : addr -> addr -> Assertion.
  Parameter store_queue_head : addr -> addr -> Assertion.
  Parameter store_queue_tail : addr -> addr -> Assertion.

End DllCellSig.

Module Type DllCellPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Cell : DllCellSig ArchImpl Endian Rules).

Local Open Scope sac_scope.
Include GenericDllPredSig ArchImpl Endian Rules.

Definition dlistrep : addr -> addr -> list elem_type -> Assertion :=
  generic_dlistrep store_data store_next store_prev.

Definition dllseg : addr -> addr -> addr -> addr -> list elem_type -> Assertion :=
  generic_dllseg store_data store_next store_prev.

Definition store_queue : addr -> list elem_type -> Assertion :=
  generic_store_queue store_data store_next store_prev store_queue_head store_queue_tail.

Lemma dllseg_len1: forall (x px nx: addr) (a: elem_type),
  x <> NULL ->
  store_data x a **
  store_next x nx **
  store_prev x px |--
  dllseg x nx px x [a].
Proof.
  intros.
  apply (generic_dllseg_len1 store_data store_next store_prev); auto.
Qed.

Lemma dllseg_dllseg: forall (x y z px py pz: addr) l1 l2,
  dllseg x y px py l1 **
  dllseg y z py pz l2 |--
  dllseg x z px pz (l1 ++ l2).
Proof.
  intros.
  apply (generic_dllseg_dllseg store_data store_next store_prev).
Qed.

Lemma dllseg_head_zero: forall x y px py l,
  x = 0 ->
  dllseg x y px py l |--
  “ y = 0 ” && “ px = py ” && “ l = nil ” && emp.
Proof.
  intros.
  apply (generic_dllseg_head_zero store_data store_next store_prev); auto.
Qed.

Lemma dllseg_head_neq: forall x y px py l,
  x <> y ->
  dllseg x y px py l |--
  EX z a l0,
    “ l = a :: l0 ” &&
    store_data x a **
    store_next x z **
    store_prev x px **
    dllseg z y x py l0.
Proof.
  intros.
  apply (generic_dllseg_head_neq store_data store_next store_prev); auto.
Qed.

Lemma dllseg_head_neq_destruct_tail_aux: forall x y px py l,
  dllseg x y px py l |--
  “ x = y ” && “ px = py ” && “ l = nil ” && emp ||
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail_aux store_data store_next store_prev).
Qed.

Lemma dllseg_head_neq_destruct_tail: forall x y px py l,
  x <> y ->
  dllseg x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail store_data store_next store_prev); auto.
Qed.

Lemma dllseg_head_neq_destruct_tail': forall x y px py l,
  px <> py ->
  dllseg x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    store_data py a **
    store_next py y **
    store_prev py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail' store_data store_next store_prev); auto.
Qed.

Lemma dll_zero : forall (x prev : addr) (l : list elem_type),
  x = NULL ->
  dlistrep x prev l |-- “ l = nil ” && emp.
Proof.
  intros.
  apply (generic_dll_zero store_data store_next store_prev); auto.
Qed.

Lemma dll_not_zero: forall x prev l,
  x <> NULL ->
  dlistrep x prev l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      store_data x a **
      store_next x y **
      store_prev x prev **
      dlistrep y x l0.
Proof.
  intros.
  apply (generic_dll_not_zero store_data store_next store_prev); auto.
Qed.

Lemma dllseg_dlistrep : forall x y px py l1 l2,
  dllseg x y px py l1 ** dlistrep y py l2 |-- dlistrep x px (l1 ++ l2).
Proof.
  intros.
  apply (generic_dllseg_dlistrep store_data store_next store_prev).
Qed.

End DllCellPredSig.

Module Type DllFieldAddrSig.
  Parameter data_addr : addr -> addr.
  Parameter next_addr : addr -> addr.
  Parameter prev_addr : addr -> addr.
  Parameter queue_head_addr : addr -> addr.
  Parameter queue_tail_addr : addr -> addr.
End DllFieldAddrSig.

Module DllIntPtrCell
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Fields : DllFieldAddrSig) <: DllCellSig ArchImpl Endian Rules.

Local Open Scope sac_scope.

Definition elem_type := Z.
Definition store_data (x : addr) (a : elem_type) : Assertion := data_addr x # Int |-> a.
Definition store_next (x y : addr) : Assertion := next_addr x # Ptr |-> y.
Definition store_prev (x prev : addr) : Assertion := prev_addr x # Ptr |-> prev.
Definition store_queue_head (x h : addr) : Assertion := queue_head_addr x # Ptr |-> h.
Definition store_queue_tail (x t : addr) : Assertion := queue_tail_addr x # Ptr |-> t.

End DllIntPtrCell.

Module Type DllPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Fields : DllFieldAddrSig).

  Module Cell := DllIntPtrCell ArchImpl Endian Rules Fields.
  Include DllCellPredSig ArchImpl Endian Rules Cell.

End DllPredSig.
