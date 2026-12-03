Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope string.
Local Open Scope list.

From MonadLib Require Import MonadLib.
Export StateRelMonad. 
From MonadLib.Examples Require Export mergesort.
Export MonadNotation.
Local Open Scope monad.

Definition maketuple (x p :list Z): ((list Z) * (list Z)) := (x, p).
Definition applyf {A B: Type} (f: A -> B) (a: A) := f a.

Lemma wand_identity__split_rec : forall P : naive_C_Rules.Assertion,
  naive_C_Rules.derivable1 naive_C_Rules.emp (naive_C_Rules.wand P P).
Proof.
  intros P.
  naive_C_Rules.apply_sepcon_adjoint.
  intros st [st1 [st2 [Hjoin [Hemp HP]]]].
  pose proof (naive_C_Rules.unit_spec st2 st st1 Hemp
    (naive_C_Rules.join_comm st1 st2 st Hjoin)) as Heq.
  subst st. exact HP.
Qed.
