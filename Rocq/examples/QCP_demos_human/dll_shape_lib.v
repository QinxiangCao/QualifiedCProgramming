From Stdlib Require Import ZArith Bool List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope list.
From Stdlib Require Import String.
Local Open Scope string.

Import naive_C_Rules.
Local Open Scope sac_scope.
From SimpleC.EE.QCP_demos_human Require Export dll_queue_lib.

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Import CNotation.

Definition dlistrep_shape (x prev: addr) : Assertion :=
  EX l: list Z, dlistrep x prev l.

Definition dllseg_shape (x px py y: addr) : Assertion :=
  EX l: list Z, dllseg x y px py l.

Lemma dlistrep_shape_intro : forall (x prev: addr) (l: list Z),
  dlistrep x prev l |-- dlistrep_shape x prev.
Proof.
  intros.
  unfold dlistrep_shape at 1.
  Exists l.
  cancel (dlistrep x prev l).
Qed.

Lemma dllseg_shape_intro : forall (x px py y: addr) (l: list Z),
  dllseg x y px py l |-- dllseg_shape x px py y.
Proof.
  intros.
  unfold dllseg_shape.
  Exists l.
  cancel (dllseg x y px py l).
Qed.

Lemma dlistrep_zero : forall (x prev: Z), x = NULL -> dlistrep_shape x prev |-- emp.
Proof.
  intros.
  unfold dlistrep_shape.
  Intros l.
  sep_apply dll_zero; auto.
  Intros.
  cancel.
Qed.

Lemma dlistrep_not_zero : forall (x prev: Z), x <> NULL -> dlistrep_shape x prev |-- EX v y, &(x # struct "list" ->ₛ "data") # Int |-> v **
  &(x # struct "list" ->ₛ "next") # Ptr |-> y **
  &(x # struct "list" ->ₛ "prev") # Ptr |-> prev ** dlistrep_shape y x.
Proof.
  intros.
  unfold dlistrep_shape at 1.
  Intros l.
  sep_apply dll_not_zero; auto.
  Intros y a l0.

  Exists a y.
  unfold dlistrep_shape.
  Exists l0.
  cancel (dlistrep y x l0).
  cancel.
Qed.

Lemma dllseg_dlistrep_shape : forall x y px py,
  dllseg_shape x px py y ** dlistrep_shape y py |-- dlistrep_shape x px.
Proof.
  unfold dllseg_shape at 1.
  unfold dlistrep_shape at 1.
  intros.
  Intros l1 l2.
  unfold dlistrep_shape.
  Exists (l1 ++ l2)%list.
  sep_apply dllseg_dlistrep; auto.

  cancel (dlistrep x px (List.app l1 l2)).
Qed.

Lemma dllseg_shape_len1: forall (x px nx: addr) (a: Z),
  x <> NULL ->
  &(x # struct "list" ->ₛ "data") # Int |-> a **
  &(x # struct "list" ->ₛ "next") # Ptr |-> nx **
  &(x # struct "list" ->ₛ "prev") # Ptr |-> px |--
  dllseg_shape x px x nx.
Proof.
  intros.
  simpl.
  Exists [a].
  sep_apply dllseg_len1 ; auto.
  cancel.
Qed.

Lemma dllseg_dllseg_shape: forall (x y z px py pz: addr),
  dllseg_shape x px py y **
  dllseg_shape y py pz z |--
  dllseg_shape x px pz z.
Proof.
  intros. unfold dllseg_shape.
  Intros l1 l2. Exists (l1 ++ l2)%list.
  sep_apply (dllseg_dllseg x y z px py pz) ; auto.

  cancel (dllseg x z px pz (List.app l1 l2)).
Qed.

Lemma dllseg_shape_extend_tail_len1:
  forall (x px py y z: addr) (a: Z),
    y <> NULL ->
    &(y # struct "list" ->ₛ "data") # Int |-> a **
    (&(y # struct "list" ->ₛ "next") # Ptr |-> z **
    (&(y # struct "list" ->ₛ "prev") # Ptr |-> py **
    dllseg_shape x px py y)) |--
    dllseg_shape x px y z.
Proof.
  intros.
  unfold dllseg_shape at 1.
  Intros l.
  unfold dllseg_shape.
  Exists (l ++ a :: nil)%list.
  sep_apply (dllseg_len1 y py z a); auto.
  sep_apply (dllseg_dllseg x y z px py y l [a]); auto.

  cancel (dllseg x z px y (List.app l [a])).
Qed.

Lemma dllseg_split_head : forall (x px py y: addr),
  x <> y ->
  dllseg_shape x px py y |--
  EX z a, &(x # struct "list" ->ₛ "data") # Int |-> a **
  &(x # struct "list" ->ₛ "next") # Ptr |-> z **
  &(x # struct "list" ->ₛ "prev") # Ptr |-> px ** dllseg_shape z x py y.
Proof.
  intros.
  unfold dllseg_shape at 1.
  Intros l.
  sep_apply dllseg_head_neq ; auto.
  Intros z a l0.
  Exists z a.
  sep_apply_r_atomic (dllseg_shape_intro z x py y l0).
  cancel (dllseg z y x py l0).
  cancel (&(x # struct "list" ->ₛ "data") # Int |-> a).
  cancel (&(x # struct "list" ->ₛ "next") # Ptr |-> z).
  cancel (&(x # struct "list" ->ₛ "prev") # Ptr |-> px).
Qed.

Lemma dllseg_split_tail : forall (x px py y: addr),
  x <> y ->
  dllseg_shape x px py y |--
  EX z a, “ py <> 0 ” && &(py # struct "list" ->ₛ "data") # Int |-> a **
  &(py # struct "list" ->ₛ "next") # Ptr |-> y **
  &(py # struct "list" ->ₛ "prev") # Ptr |-> z ** dllseg_shape x px z py.
Proof.
  intros.
  unfold dllseg_shape at 1.
  Intros l.
  sep_apply dllseg_head_neq_destruct_tail ; auto.
  Intros z l0 a.

  Exists z a.
  unfold dllseg_shape.
  Exists l0.
  split_pure_spatial.
  - cancel (dllseg x py px z l0). cancel.
  - dump_pre_spatial.
    exact H1.
Qed.

Lemma dllseg_split_tail' : forall (x px py y: addr),
  px <> py ->
  dllseg_shape x px py y |--
  EX z a, “ py <> 0 ” && &(py # struct "list" ->ₛ "data") # Int |-> a **
  &(py # struct "list" ->ₛ "next") # Ptr |-> y **
  &(py # struct "list" ->ₛ "prev") # Ptr |-> z ** dllseg_shape x px z py.
Proof.
  intros.
  unfold dllseg_shape at 1.
  Intros l.
  sep_apply dllseg_head_neq_destruct_tail' ; auto.
  Intros z l0 a.

  Exists z a.
  unfold dllseg_shape.
  Exists l0.
  split_pure_spatial.
  - cancel (dllseg x py px z l0). cancel.
  - dump_pre_spatial.
    exact H1.
Qed.

End WithCEnv.
