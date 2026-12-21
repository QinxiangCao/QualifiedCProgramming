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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Export sll_lib.

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Import CNotation.

Definition listrep (x : addr) : Assertion :=
  EX l: list Z, sll x l.

Definition lseg (x y: addr): Assertion :=
  EX l: list Z, sllseg x y l.

Definition listboxseg (x y: addr): Assertion :=
  EX l: list Z, sllbseg x y l.

Definition sll_tag (x : addr) : Prop := True.

Lemma listrep_zero : forall (x : Z), x = NULL -> listrep x |-- emp.
Proof.
  intros.
  unfold listrep.
  Intros l.
  sep_apply sll_zero; auto. Intros. cancel.
Qed.

Lemma listrep_nonzero : forall (x : Z), x <> NULL -> listrep x |-- EX y a, &(x # struct "list" ->ₛ "data") # Int |-> a ** &(x # struct "list" ->ₛ "next") # Ptr |-> y ** listrep y.
Proof.
  intros.
  unfold listrep.
  Intros l. 
  sep_apply (sll_not_zero x l); auto.
  Intros y a l0.
  Exists y a l0. cancel.
Qed.

Lemma lseg_len1: forall x a y,
  x <> NULL ->
  &(x # struct "list" ->ₛ "data") # Int |-> a **
  &(x # struct "list" ->ₛ "next") # Ptr |-> y |--
  lseg x y.
Proof.
  intros. unfold lseg.
  sep_apply sllseg_len1; auto.
  Exists [a].
  cancel.
Qed.

Lemma lseg_lseg: forall x y z,
  lseg x y ** lseg y z |--
  lseg x z.
Proof.
  intros.
  unfold lseg.
  Intros l1 l2. Exists (l1 ++ l2)%list.
  sep_apply (sllseg_sllseg x y). cancel.
Qed.

Lemma lseg_listrep : forall (x y : addr), 
   lseg x y ** listrep y |-- listrep x.
Proof.
  intros.
  unfold lseg, listrep.
  Intros l1 l2. Exists (l1 ++ l2)%list.
  sep_apply (sllseg_sll x y); auto.
  cancel.
Qed.

End WithCEnv.
