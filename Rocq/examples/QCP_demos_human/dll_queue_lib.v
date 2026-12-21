From SimpleC.SL.PredModule Require Export FullPredDef.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac_scope.

Module DllPredicates.
Include GenericDllPredSig Arch32 BigEndian naive_C_Rules.
Section ProgramPredicates.
Context {programEnv : CNotation.CEnv}.
Import CNotation.

Definition dlistrep : addr -> addr -> list Z -> Assertion :=
  generic_dlistrep (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y).

Definition dllseg : addr -> addr -> addr -> addr -> list Z -> Assertion :=
  generic_dllseg (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y).

Definition store_queue : addr -> list Z -> Assertion :=
  generic_store_queue (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) (fun x y => &(x # struct "queue" ->ₛ "head") # Ptr |-> y) (fun x y => &(x # struct "queue" ->ₛ "tail") # Ptr |-> y).

Lemma dllseg_len1: forall (x px nx: addr) (a: Z),
  x <> NULL ->
  (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) x a **
  (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) x nx **
  (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) x px |--
  dllseg x nx px x [a].
Proof.
  intros.
  apply (generic_dllseg_len1 (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dllseg_dllseg: forall (x y z px py pz: addr) l1 l2,
  dllseg x y px py l1 **
  dllseg y z py pz l2 |--
  dllseg x z px pz (l1 ++ l2).
Proof.
  intros.
  apply (generic_dllseg_dllseg (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)).
Qed.

Lemma dllseg_head_zero: forall x y px py l,
  x = 0 ->
  dllseg x y px py l |--
  “ y = 0 ” && “ px = py ” && “ l = nil ” && emp.
Proof.
  intros.
  apply (generic_dllseg_head_zero (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dllseg_head_neq: forall x y px py l,
  x <> y ->
  dllseg x y px py l |--
  EX z a l0,
    “ l = a :: l0 ” &&
    (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) x a **
    (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) x z **
    (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) x px **
    dllseg z y x py l0.
Proof.
  intros.
  apply (generic_dllseg_head_neq (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dllseg_head_neq_destruct_tail_aux: forall x y px py l,
  dllseg x y px py l |--
  “ x = y ” && “ px = py ” && “ l = nil ” && emp ||
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) py a **
    (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) py y **
    (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail_aux (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)).
Qed.

Lemma dllseg_head_neq_destruct_tail: forall x y px py l,
  x <> y ->
  dllseg x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) py a **
    (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) py y **
    (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dllseg_head_neq_destruct_tail': forall x y px py l,
  px <> py ->
  dllseg x y px py l |--
  EX z l0 a,
    “ py <> 0 ” &&
    “ l = (l0 ++ a :: nil)%list ” &&
    dllseg x py px z l0 **
    (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) py a **
    (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) py y **
    (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) py z.
Proof.
  intros.
  apply (generic_dllseg_head_neq_destruct_tail' (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dll_zero : forall (x prev : addr) (l : list Z),
  x = NULL ->
  dlistrep x prev l |-- “ l = nil ” && emp.
Proof.
  intros.
  apply (generic_dll_zero (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dll_not_zero: forall x prev l,
  x <> NULL ->
  dlistrep x prev l |--
    EX y a l0,
      “ l = a :: l0 ” &&
      (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) x a **
      (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) x y **
      (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y) x prev **
      dlistrep y x l0.
Proof.
  intros.
  apply (generic_dll_not_zero (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)); auto.
Qed.

Lemma dllseg_dlistrep : forall x y px py l1 l2,
  dllseg x y px py l1 ** dlistrep y py l2 |-- dlistrep x px (l1 ++ l2).
Proof.
  intros.
  apply (generic_dllseg_dlistrep (fun x a => &(x # struct "list" ->ₛ "data") # Int |-> a) (fun x y => &(x # struct "list" ->ₛ "next") # Ptr |-> y) (fun x y => &(x # struct "list" ->ₛ "prev") # Ptr |-> y)).
Qed.


End ProgramPredicates.
End DllPredicates.
Export DllPredicates.
