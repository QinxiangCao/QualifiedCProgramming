From Stdlib Require Import ZArith Bool List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From compcert.lib Require Import Integers.
Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope list.
From Stdlib Require Import String.
Local Open Scope string.

Import naive_C_Rules.
Local Open Scope sac.

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Import CNotation.

Fixpoint sll (x: addr) (l: list Z): Assertion :=
  match l with
    | nil     => “ x = NULL ” && emp
    | a :: l0 => “ x <> NULL ” && 
                 EX y: addr,
                   &(x # struct "list" ->ₛ "data") # Int |-> a **
                   &(x # struct "list" ->ₛ "next") # Ptr |-> y **
                   sll y l0
  end.

Fixpoint sllseg (x y: addr) (l: list Z): Assertion :=
  match l with
    | nil     => “ x = y ” && emp
    | a :: l0 => “ x <> NULL ” && 
                 EX z: addr,
                   &(x # struct "list" ->ₛ "data") # Int |-> a **
                   &(x # struct "list" ->ₛ "next") # Ptr |-> z **
                   sllseg z y l0
  end.

Fixpoint sllbseg (x y: addr) (l: list Z): Assertion :=
  match l with
    | nil     => “ x = y ” && emp
    | a :: l0 => EX z: addr,
                   “ z <> NULL ” && 
                   x # Ptr |-> z **
                   &(z # struct "list" ->ₛ "data") # Int |-> a **
                   sllbseg (&(z # struct "list" ->ₛ "next")) y l0
  end.

Lemma sll_zero: forall x l,
  x = NULL ->
  sll x l |-- “ l = nil ” && emp.
Proof.
  intros. destruct l.
  + simpl. Intros.
    split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  + simpl. Intros x0. tauto.
Qed.

Lemma sll_not_zero: forall x l,
  x <> NULL ->
  sll x l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      &(x # struct "list" ->ₛ "data") # Int |-> a **
      &(x # struct "list" ->ₛ "next") # Ptr |-> y **
      sll y l0.
Proof.
  intros. destruct l.
  + simpl. Intros. tauto.
  + simpl. Intros y. Exists y z l.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; reflexivity].
Qed.

Lemma sll_not_zero': forall x l,
  x <> NULL ->
  sll x l |-- “ l <> nil ”.
Proof.
  intros. destruct l.
  + simpl. Intros. tauto.
  + simpl. Intros y. dump_pre_spatial. congruence.
Qed.

Lemma sllseg_len1: forall x a y,
  x <> NULL ->
  &(x # struct "list" ->ₛ "data") # Int |-> a **
  &(x # struct "list" ->ₛ "next") # Ptr |-> y |--
  sllseg x y [a].
Proof.
  intros. simpl sllseg. Exists y.
  split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; auto].
Qed.

Lemma sllseg_sllseg: forall x y z l1 l2,
  sllseg x y l1 ** sllseg y z l2 |--
  sllseg x z (l1 ++ l2).
Proof.
  intros. revert x; induction l1; simpl sllseg; intros.
  + Intros. subst y. cancel.
  + Intros z0. Exists z0. sep_apply IHl1.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

Lemma sllseg_sll: forall x y l1 l2,
  sllseg x y l1 ** sll y l2 |--
  sll x (l1 ++ l2).
Proof.
  intros. revert x; induction l1; simpl sllseg; simpl sll; intros.
  + Intros. subst y. cancel.
  + Intros z0. Exists z0. sep_apply IHl1.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

Lemma sllbseg_2_sllseg: forall x y z l,
  sllbseg x y l ** y # Ptr |-> z |--
  EX y': addr, x # Ptr |-> y' ** sllseg y' z l.
Proof.
  intros. revert x; induction l; simpl; intros.
  + Intros. subst x. Exists z.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; reflexivity].
  + Intros x_v. Exists x_v. sep_apply IHl. Intros y'. Exists y'.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

Lemma sllbseg_len1: forall (x y: addr) (a: Z),
  y <> 0 ->
  x # Ptr |-> y **
  &( y # struct "list" ->ₛ "data") # Int |-> a |--
  sllbseg x (&( y # struct "list" ->ₛ "next")) [a].
Proof.
  intros. simpl. Exists y.
  split_pure_spatial; [repeat progress cancel; try reflexivity | split_pures; dump_pre_spatial; auto].
Qed.

Lemma sllbseg_sllbseg: forall x y z l1 l2,
  sllbseg x y l1 ** sllbseg y z l2 |--
  sllbseg x z (l1 ++ l2).
Proof.
  intros. revert x; induction l1; simpl; intros.
  + Intros. subst x. cancel.
  + Intros u. Exists u. sep_apply IHl1.
    split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed.

Lemma sllseg_0_sll: forall x l,
  sllseg x 0 l |-- sll x l.
Proof.
  intros. revert x. induction l; try easy.
  simpl. intros. Intros z. Exists z. sep_apply IHl.
  split_pure_spatial; [repeat progress cancel; try reflexivity | dump_pre_spatial; assumption].
Qed. 


Lemma sll_length : forall x l, 
  sll x l |-- store_align4_n (Zlength l * 2).
Proof.
  intros.
  revert x.
  induction l; simpl; intros.
  - Intros. Exists nil.
    split_pure_spatial.
    + cbn [store_align4_list]. cancel.
    + dump_pre_spatial. repeat split; constructor.
  - Intros. Intros y.
    sep_apply IHl.
    sep_apply store_int_align4.
    sep_apply (store_ptr_align4 (&(x # struct "list" ->ₛ "next")) y ltac:(solve_arch) ltac:(exists 1; reflexivity)).
    sep_apply store_align4_merge.
    sep_apply (store_align4_merge (1 + 1) (Zlength l * 2)).
    assert ( 1 + 1 + Zlength l * 2 = Zlength (a :: l) * 2) by (rewrite Zlength_cons ; lia).
    rewrite H0. cancel.
Qed.
   
Lemma sll_length_max : forall x l, 
  sll x l |-- “ Zlength l * 2 <= Int.max_unsigned / 4 + 1 ”.
Proof.
  intros.
  sep_apply sll_length.
  prop_apply store_align4_n_valid.
  Intros.
  replace addr_max_unsigned with Int.max_unsigned in H by solve_arch.
  dump_pre_spatial. assumption.
Qed.

End WithCEnv.
