From SimpleC.SL.PredModule Require Export FullPredDef.
From SimpleC.EE.QCP_demos_human Require Import bst_def_h_program.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
#[local] Existing Instance bst_def_h_program.ProgramCEnv | 0.
Local Open Scope sac_scope.

Module BstFields <: BstFieldAddrSig.
  Local Open Scope sac_scope.
  Definition key_addr (x : addr) : addr := &(x # struct "tree" ->ₛ "key").
  Definition value_addr (x : addr) : addr := &(x # struct "tree" ->ₛ "value").
  Definition left_addr (x : addr) : addr := &(x # struct "tree" ->ₛ "left").
  Definition right_addr (x : addr) : addr := &(x # struct "tree" ->ₛ "right").
End BstFields.

Module BstPredicates.
  Include BstPredSig Arch32 BigEndian naive_C_Rules BstFields.
End BstPredicates.

Export BstPredicates.

Theorem store_ptb_store_tree_ptr_first:
  forall p2_root p2 p pt tr,
    p2 # Ptr |-> p **
    store_ptb p2 p2_root pt **
    store_tree p tr
    |-- EX p_root,
          p2_root # Ptr |-> p_root **
          store_tree p_root (combine_tree pt tr).
Proof.
  intros.
  sep_apply BstPredicates.store_ptb_store_tree.
  cancel.
Qed.

Theorem store_ptb_LH:
  forall p2_fa p_fa p_bro k v tr,
    p_fa <> NULL -> INT_MIN <= k <= INT_MAX ->
    p2_fa # Ptr |-> p_fa **
    &(p_fa # struct "tree" ->ₛ "key") # Int |-> k **
    &(p_fa # struct "tree" ->ₛ "value") # Int |-> v **
    &(p_fa # struct "tree" ->ₛ "right") # Ptr |-> p_bro **
    store_tree p_bro tr |--
    store_ptb (&(p_fa # struct "tree" ->ₛ "left")) p2_fa (LH k v tr :: nil).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_ptb_LH; assumption.
Qed.

Theorem store_pt_LH:
  forall p p_fa p_bro k v tr,
    p_fa <> NULL -> INT_MIN <= k <= INT_MAX ->
    &(p_fa # struct "tree" ->ₛ "key") # Int |-> k **
    &(p_fa # struct "tree" ->ₛ "value") # Int |-> v **
    &(p_fa # struct "tree" ->ₛ "left") # Ptr |-> p **
    &(p_fa # struct "tree" ->ₛ "right") # Ptr |-> p_bro **
    store_tree p_bro tr |-- store_pt p p_fa (LH k v tr :: nil).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_pt_LH; assumption.
Qed.

Theorem store_ptb_RH:
  forall p2_fa p_fa p_bro k v tr,
    p_fa <> NULL -> INT_MIN <= k <= INT_MAX ->
    p2_fa # Ptr |-> p_fa **
    &(p_fa # struct "tree" ->ₛ "key") # Int |-> k **
    &(p_fa # struct "tree" ->ₛ "value") # Int |-> v **
    &(p_fa # struct "tree" ->ₛ "left") # Ptr |-> p_bro **
    store_tree p_bro tr |--
    store_ptb (&(p_fa # struct "tree" ->ₛ "right")) p2_fa (RH k v tr :: nil).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_ptb_RH; assumption.
Qed.

Theorem store_pt_RH:
  forall p p_fa p_bro k v tr,
    p_fa <> NULL -> INT_MIN <= k <= INT_MAX ->
    &(p_fa # struct "tree" ->ₛ "key") # Int |-> k **
    &(p_fa # struct "tree" ->ₛ "value") # Int |-> v **
    &(p_fa # struct "tree" ->ₛ "right") # Ptr |-> p **
    &(p_fa # struct "tree" ->ₛ "left") # Ptr |-> p_bro **
    store_tree p_bro tr |-- store_pt p p_fa (RH k v tr :: nil).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_pt_RH; assumption.
Qed.

Theorem store_tree_not_zero:
  forall p tr,
    p <> 0 -> store_tree p tr |--
    EX l0 k v r0 pl pr,
      “ tr = make_tree l0 k v r0 ” &&
      “ INT_MIN <= k <= INT_MAX ” && “ p <> NULL ” &&
      “ INT_MIN <= k <= INT_MAX ” &&
      &(p # struct "tree" ->ₛ "key") # Int |-> k **
      &(p # struct "tree" ->ₛ "value") # Int |-> v **
      &(p # struct "tree" ->ₛ "left") # Ptr |-> pl **
      &(p # struct "tree" ->ₛ "right") # Ptr |-> pr **
      store_tree pl l0 ** store_tree pr r0.
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_tree_not_zero. exact H.
Qed.

Theorem store_tree_size_1:
  forall p k v,
    p <> 0 -> INT_MIN <= k <= INT_MAX ->
    &(p # struct "tree" ->ₛ "key") # Int |-> k **
    &(p # struct "tree" ->ₛ "value") # Int |-> v **
    &(p # struct "tree" ->ₛ "left") # Ptr |-> 0 **
    &(p # struct "tree" ->ₛ "right") # Ptr |-> 0
    |-- store_tree p (make_tree empty k v empty).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_tree_size_1; assumption.
Qed.

Theorem store_tree_make_tree:
  forall p k v pl pr l0 r0,
    p <> 0 -> INT_MIN <= k <= INT_MAX ->
    &(p # struct "tree" ->ₛ "key") # Int |-> k **
    &(p # struct "tree" ->ₛ "value") # Int |-> v **
    &(p # struct "tree" ->ₛ "left") # Ptr |-> pl **
    &(p # struct "tree" ->ₛ "right") # Ptr |-> pr **
    store_tree pl l0 ** store_tree pr r0
    |-- store_tree p (make_tree l0 k v r0).
Proof.
  intros. unfold BstFields.key_addr, BstFields.value_addr,
    BstFields.left_addr, BstFields.right_addr.
  apply BstPredicates.store_tree_make_tree; assumption.
Qed.
