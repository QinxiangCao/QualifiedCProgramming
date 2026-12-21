From Stdlib Require Import ZArith Bool String List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_human Require Import avl_def_h_program.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.
From Stdlib Require Import Orders OrdersFacts.
From AUXLib Require Import BinaryTree OrdersDecFact.

Definition key := Z.
Definition value := Z.

Inductive tree : Type :=
  | empty : tree
  | make_tree : tree -> tree -> tree.

(* Definition valid_height (h hl hr: Z): Prop :=
    h = Z.max hl hr + 1. *)

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Context {treeLayout : @avl_def_h_program.RecordLayouttree cenv_inst Arch32.pointer_model}.

Fixpoint store_tree (p: addr) (tr: tree): Assertion :=
    match tr with
    | empty =>
        “ p = NULL ” && emp
    | make_tree l r =>
        EX pl pr k v h,
            “ p <> NULL ” &&
            &(p # struct "tree" ->ₛ "key") # Int |-> k **
            &(p # struct "tree" ->ₛ "value") # Int |-> v **
            &(p # struct "tree" ->ₛ "height") # UChar |-> h **
            &(p # struct "tree" ->ₛ "lchild") # Ptr |-> pl **
            &(p # struct "tree" ->ₛ "rchild") # Ptr |-> pr **
            store_tree pl l **
            store_tree pr r
    end.

Definition store_tree_shape (p:addr): Assertion :=
    EX tr, store_tree p tr.

Definition store_non_empty_tree (p: addr): Assertion :=
    “ p <> NULL ” && store_tree_shape p.

Definition single_tree_node (p: addr) (k: key) (v: value) (h: Z) (l r: addr): Assertion :=
    &(p # struct "tree" ->ₛ "key") # Int |-> k **
    &(p # struct "tree" ->ₛ "value") # Int |-> v **
    &(p # struct "tree" ->ₛ "height") # UChar |-> h **
    &(p # struct "tree" ->ₛ "lchild") # Ptr |-> l **
    &(p # struct "tree" ->ₛ "rchild") # Ptr |-> r.

End WithCEnv.

