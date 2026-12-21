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
From compcert.lib Require Import Integers.
Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope list.
Require Import String.
Local Open Scope string.

Module Type GenericSllPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian).

Local Open Scope sac_scope.

Fixpoint generic_sll {A: Type}
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion)
  (x: addr) (l: list A): Assertion :=
  match l with
    | nil     => “ x = NULL ” && emp
    | a :: l0 => “ x <> NULL ” &&
                 EX y: addr,
                   store_data x a **
                   store_link x y **
                   generic_sll store_data store_link y l0
  end.

Fixpoint generic_sllseg {A: Type}
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion)
  (x y: addr) (l: list A): Assertion :=
  match l with
    | nil     => “ x = y ” && emp
    | a :: l0 => “ x <> NULL ” &&
                 EX z: addr,
                   store_data x a **
                   store_link x z **
                   generic_sllseg store_data store_link z y l0
  end.

Fixpoint generic_sllbseg {A: Type}
  (store_data: addr -> A -> Assertion)
  (store_link_slot: addr -> addr -> Assertion)
  (link_addr: addr -> addr)
  (x y: addr) (l: list A): Assertion :=
  match l with
    | nil     => “ x = y ” && emp
    | a :: l0 => EX z: addr,
                   “ z <> NULL ” &&
                   store_link_slot x z **
                   store_data z a **
                   generic_sllbseg store_data store_link_slot link_addr (link_addr z) y l0
  end.

Lemma generic_sll_zero: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x l,
  x = NULL ->
  generic_sll store_data store_link x l |-- “ l = nil ” && emp.
Proof.
  intros.
  destruct l.
  + entailer!.
  + simpl.
    Intros. Intros x0.
    entailer!.
Qed.

Lemma generic_sll_not_zero: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x l,
  x <> NULL ->
  generic_sll store_data store_link x l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      store_data x a **
      store_link x y **
      generic_sll store_data store_link y l0.
Proof.
  intros.
  destruct l as [| a l0].
  + simpl.
    Intros.
    tauto.
  + simpl. Intros.
    Intros y.
    Exists y a l0.
    entailer!.
Qed.

Lemma generic_sll_not_zero': forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x l,
  x <> NULL ->
  generic_sll store_data store_link x l |-- “ l <> nil ”.
Proof.
  intros.
  destruct l.
  + simpl.
    Intros.
    tauto.
  + simpl. Intros.
    Intros y.
    entailer!.
    congruence.
Qed.

Lemma generic_sllseg_len1: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x a y,
  x <> NULL ->
  store_data x a **
  store_link x y |--
  generic_sllseg store_data store_link x y [a].
Proof.
  intros.
  simpl generic_sllseg.
  Exists y.
  entailer!.
Qed.

Lemma generic_sllseg_sllseg: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x y z l1 l2,
  generic_sllseg store_data store_link x y l1 **
  generic_sllseg store_data store_link y z l2 |--
  generic_sllseg store_data store_link x z (l1 ++ l2).
Proof.
  intros.
  revert x; induction l1; simpl generic_sllseg; intros.
  + Intros.
    subst y.
    entailer!.
  + Intros. Intros z0.
    Exists z0.
    sep_apply IHl1.
    entailer!.
Qed.

Lemma generic_sllseg_sll: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x y l1 l2,
  generic_sllseg store_data store_link x y l1 **
  generic_sll store_data store_link y l2 |--
  generic_sll store_data store_link x (l1 ++ l2).
Proof.
  intros.
  revert x; induction l1; simpl generic_sllseg; simpl generic_sll; intros.
  + Intros.
    subst y.
    entailer!.
  + Intros. Intros z0.
    Exists z0.
    sep_apply IHl1.
    entailer!.
Qed.

Lemma generic_sllbseg_2_sllseg: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion)
  (store_link_slot: addr -> addr -> Assertion)
  (link_addr: addr -> addr),
  (forall x y, store_link_slot (link_addr x) y |-- store_link x y) ->
  forall x y z l,
  generic_sllbseg store_data store_link_slot link_addr x y l **
  store_link_slot y z |--
  EX y': addr, store_link_slot x y' **
    generic_sllseg store_data store_link y' z l.
Proof.
  intros A store_data store_link store_link_slot link_addr Hslot.
  intros.
  revert x; induction l; simpl; intros.
  + Intros.
    subst x.
    Exists z; entailer!.
  + Intros x_v.
    sep_apply IHl.
    Intros y'.
    Exists x_v.
    simpl generic_sllseg.
    Exists y'.
    sep_apply Hslot.
    entailer!.
Qed.

Lemma generic_sllbseg_len1: forall A
  (store_data: addr -> A -> Assertion)
  (store_link_slot: addr -> addr -> Assertion)
  (link_addr: addr -> addr) (x y: addr) (a: A),
  y <> 0 ->
  store_link_slot x y **
  store_data y a |--
  generic_sllbseg store_data store_link_slot link_addr x (link_addr y) [a].
Proof.
  intros.
  simpl.
  Exists y.
  entailer!.
Qed.

Lemma generic_sllbseg_sllbseg: forall A
  (store_data: addr -> A -> Assertion)
  (store_link_slot: addr -> addr -> Assertion)
  (link_addr: addr -> addr) x y z l1 l2,
  generic_sllbseg store_data store_link_slot link_addr x y l1 **
  generic_sllbseg store_data store_link_slot link_addr y z l2 |--
  generic_sllbseg store_data store_link_slot link_addr x z (l1 ++ l2).
Proof.
  intros.
  revert x; induction l1; simpl; intros.
  + entailer!.
    subst x.
    entailer!.
  + Intros u.
    Exists u.
    entailer!.
Qed.

Lemma generic_sllseg_0_sll: forall A
  (store_data: addr -> A -> Assertion)
  (store_link: addr -> addr -> Assertion) x l,
  generic_sllseg store_data store_link x 0 l |--
  generic_sll store_data store_link x l.
Proof.
  intros. revert x.
  induction l; try easy.
  simpl. intros.
  Intros z. Exists z. entailer!.
Qed.

End GenericSllPredSig.

Module Type SllCellSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian).
  Local Open Scope sac_scope.
  Parameter elem_type : Type.
  Parameter store_data : addr -> elem_type -> Assertion.
  Parameter store_link : addr -> addr -> Assertion.
  Parameter link_addr : addr -> addr.
  Parameter store_link_slot : addr -> addr -> Assertion.
  Parameter store_link_from_slot : forall x y,
    store_link_slot (link_addr x) y |-- store_link x y.
End SllCellSig.

Module Type SllPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Cell : SllCellSig ArchImpl Endian Rules).

Local Open Scope sac_scope.

Include GenericSllPredSig ArchImpl Endian Rules.

Definition sll : addr -> list elem_type -> Assertion :=
  generic_sll store_data store_link.

Definition sllseg : addr -> addr -> list elem_type -> Assertion :=
  generic_sllseg store_data store_link.

Definition sllbseg : addr -> addr -> list elem_type -> Assertion :=
  generic_sllbseg store_data store_link_slot link_addr.

Lemma sll_zero: forall x l,
  x = NULL ->
  sll x l |-- “ l = nil ” && emp.
Proof.
  exact (generic_sll_zero elem_type store_data store_link).
Qed.

Lemma sll_not_zero: forall x l,
  x <> NULL ->
  sll x l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      store_data x a **
      store_link x y **
      sll y l0.
Proof.
  exact (generic_sll_not_zero elem_type store_data store_link).
Qed.

Lemma sll_not_zero': forall x l,
  x <> NULL ->
  sll x l |-- “ l <> nil ”.
Proof.
  exact (generic_sll_not_zero' elem_type store_data store_link).
Qed.

Lemma sllseg_len1: forall x a y,
  x <> NULL ->
  store_data x a **
  store_link x y |--
  sllseg x y [a].
Proof.
  exact (generic_sllseg_len1 elem_type store_data store_link).
Qed.

Lemma sllseg_sllseg: forall x y z l1 l2,
  sllseg x y l1 ** sllseg y z l2 |--
  sllseg x z (l1 ++ l2).
Proof.
  exact (generic_sllseg_sllseg elem_type store_data store_link).
Qed.

Lemma sllseg_sll: forall x y l1 l2,
  sllseg x y l1 ** sll y l2 |--
  sll x (l1 ++ l2).
Proof.
  exact (generic_sllseg_sll elem_type store_data store_link).
Qed.

Lemma sllbseg_2_sllseg: forall x y z l,
  sllbseg x y l ** store_link_slot y z |--
  EX y': addr, store_link_slot x y' ** sllseg y' z l.
Proof.
  exact (generic_sllbseg_2_sllseg
    elem_type store_data store_link store_link_slot link_addr store_link_from_slot).
Qed.

Lemma sllbseg_len1: forall (x y: addr) (a: elem_type),
  y <> 0 ->
  store_link_slot x y **
  store_data y a |--
  sllbseg x (link_addr y) [a].
Proof.
  exact (generic_sllbseg_len1 elem_type store_data store_link_slot link_addr).
Qed.

Lemma sllbseg_sllbseg: forall x y z l1 l2,
  sllbseg x y l1 ** sllbseg y z l2 |--
  sllbseg x z (l1 ++ l2).
Proof.
  exact (generic_sllbseg_sllbseg elem_type store_data store_link_slot link_addr).
Qed.

Lemma sllseg_0_sll: forall x l,
  sllseg x 0 l |-- sll x l.
Proof.
  exact (generic_sllseg_0_sll elem_type store_data store_link).
Qed. 


End SllPredSig.

Module Type SllFieldAddrSig.
  Parameter data_addr : addr -> addr.
  Parameter next_addr : addr -> addr.
End SllFieldAddrSig.

Module SllIntPtrCell
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Fields : SllFieldAddrSig)
  <: SllCellSig ArchImpl Endian Rules.
  Local Open Scope sac_scope.
  Definition elem_type : Type := Z.
  Definition store_data (x : addr) (a : elem_type) : Assertion :=
    data_addr x # Int |-> a.
  Definition store_link (x y : addr) : Assertion :=
    next_addr x # Ptr |-> y.
  Definition link_addr (x : addr) : addr := next_addr x.
  Definition store_link_slot (x y : addr) : Assertion :=
    x # Ptr |-> y.
  Lemma store_link_from_slot : forall x y,
    store_link_slot (link_addr x) y |-- store_link x y.
  Proof. intros; entailer!. Qed.
End SllIntPtrCell.

Module Type SllIntPtrPredSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (Import Rules : CStoreRulesSig ArchImpl Endian)
  (Import Fields : SllFieldAddrSig).
  Module Cell := SllIntPtrCell ArchImpl Endian Rules Fields.
  Include SllPredSig ArchImpl Endian Rules Cell.
End SllIntPtrPredSig.

Module Type SllPred32Sig
  (Import Rules : CStoreRules32Sig)
  (Import Fields : SllFieldAddrSig).

Include SllIntPtrPredSig Arch32 BigEndian Rules Fields.
Local Open Scope sac_scope.

Lemma sll_length : forall x l,
  sll x l |-- store_align4_n (Zlength l * 2).
Proof.
  intros.
  revert x.
  induction l; cbn [sll generic_sll Cell.store_data Cell.store_link]; intros.
  - Exists nil. entailer!.
    constructor.
  - Intros. Intros y.
    sep_apply IHl.
    sep_apply store_int_align4.
    sep_apply store_ptr_align4_32.
    sep_apply (store_align4_merge 1 1).
    sep_apply (store_align4_merge (1 + 1) (Zlength l * 2)).
    assert ( 1 + 1 + Zlength l * 2 = Zlength (a :: l) * 2) by (rewrite Zlength_cons ; lia).
    rewrite H0. entailer!.
Qed.
   
Lemma sll_length_max : forall x l, 
  sll x l |-- “ Zlength l * 2 <= Int.max_unsigned / 4 + 1 ”.
Proof.
  intros.
  sep_apply sll_length.
  prop_apply store_align4_n_valid.
  Intros.
  unfold_arch.
  entailer!.
Qed. 

End SllPred32Sig.
