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
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.

Import naive_C_Rules.
Local Open Scope sac.

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Import CNotation.

Definition store_queue (x: addr) (l: list Z): Assertion :=
  EX (h t: addr) (u: Z) (v: addr),
    “ t <> 0 ” &&
    &(x # struct "queue" ->ₛ "head") # Ptr |-> h **
    &(x # struct "queue" ->ₛ "tail") # Ptr |-> t **
    sllseg h t l **
    &(t # struct "list" ->ₛ "data") # Int |-> u **
    &(t # struct "list" ->ₛ "next") # Ptr |-> v.


Lemma queue_segment_snoc__enqueue : forall (h t r: Z) (l: list Z) (x u v: Z),
  t <> 0 -> r <> 0 ->
  sllseg h t l **
  &(t # struct "list" ->ₛ "data") # Int |-> x **
  &(t # struct "list" ->ₛ "next") # Ptr |-> r **
  &(r # struct "list" ->ₛ "data") # Int |-> u **
  &(r # struct "list" ->ₛ "next") # Ptr |-> v |--
  sllseg h r (l ++ [x]) **
  &(r # struct "list" ->ₛ "data") # Int |-> u **
  &(r # struct "list" ->ₛ "next") # Ptr |-> v.
Proof.
  intros h t r l x u v Ht Hr.
  sep_apply (sllseg_len1 t x r Ht).
  sep_apply (sllseg_sllseg h t r l [x]).
  cancel.
Qed.

End WithCEnv.
