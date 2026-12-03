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

Lemma generalized_small_return__generalized_results : forall l l0 X,
  Zlength l <= 8 -> Permutation l l0 -> incr l0 ->
  safeExec ATrue (gmergesortrec l) X -> safeExec ATrue (return l0) X.
Proof.
  intros l l0 X Hlen Hperm Hinc H.
  rewrite (gmergesortrec_unfold l) in H.
  unfold gmergesortrec_f in H.
  apply safeExec_choice_l in H.
  destruct H as [s [Hs Hsafe]].
  exists s. split; [exact Hs |].
  unfold safe in Hsafe |- *.
  rewrite wp_ret.
  exact (Hsafe l0 s (conj Hperm Hinc)).
Qed.
Lemma generalized_correct_safe__generalized_results : forall l,
  safeExec ATrue (gmergesortrec l)
    (fun r _ => Permutation l r /\ incr r).
Proof.
  intros l.
  eapply safeExec_X_subset.
  - apply Hoare_result_state. apply functional_correctness_gmergesort.
  - apply safeExec_result_state. exists tt. exact I.
Qed.
Lemma ordinary_correct_safe__ordinary_result : forall l,
  safeExec ATrue (mergesortrec l)
    (fun r _ => Permutation l r /\ incr r).
Proof.
  intro l. exists tt. split; [exact I |].
  intros r s Hr.
  exact (functional_correctness_mergesort l tt r s I Hr).
Qed.
