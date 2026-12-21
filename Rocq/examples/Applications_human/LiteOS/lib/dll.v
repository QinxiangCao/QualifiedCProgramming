From Stdlib Require Import ZArith Bool String List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.

Import naive_C_Rules.
Local Open Scope sac.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.glob_vars_and_defs.
Require Import SimpleC.EE.Applications_human.LiteOS.lib.Los_Verify_State_def.

Import CNotation.
Module DllPredicates.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition dllseg {A: Type} (storeA: addr -> A -> Assertion) (x px y py: addr) (l: list (DL_Node A)): Assertion :=
  (fix dllseg x px y py l :=
     match l with
     | nil     => “ x = y /\ px = py ” && emp
     | a :: l0 => EX z: addr,
                    “ x = a.(ptr) ” &&
                    storeA x a.(dll_data) **
                    &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px ** 
                    &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> z **
                    dllseg z x y py l0
     end) x px y py l.

Definition dllseg_shift {A: Type} (storeA: addr -> A -> Assertion) (px py: addr) (l: list (DL_Node A)): Assertion :=
  (fix dllseg_shift px py l :=
     match l with
     | nil     => “ px = py ” && emp
     | a :: l0 => EX x: addr,
                    “ x = a.(ptr) ” &&
                    storeA x a.(dll_data) **
                    &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px ** 
                    &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x **
                    dllseg_shift x py l0
     end) px py l.

Definition dllseg_shift_rev {A: Type} (storeA: addr -> A -> Assertion) (x y : addr) (l: list (DL_Node A)): Assertion :=
  (fix dllseg_shift_rev x y l :=
    match l with
    | nil     => “ x = y ” && emp
    | a :: l0 => EX z: addr,
                    “ x = a.(ptr) ” &&
                    storeA x a.(dll_data) **
                    &(z # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> x ** 
                    &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> z **
                    dllseg_shift_rev z y l0
    end) x y l.

Definition store_dll {A: Type} (storeA: addr -> A -> Assertion) (x: addr) (l: list (DL_Node A)): Assertion :=
  EX h pt: addr,
    &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> pt ** 
    &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> h **
    dllseg storeA h x x pt l.

Definition occupy_dll_node (x: addr): Assertion :=
  (EX __, &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> __) ** 
  (EX __, &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> __).

End CheckedList.
End DllPredicates.
Export DllPredicates.

(* Preserve explicit element-type applications while inferring the layout. *)
Notation dllseg := (@DllPredicates.dllseg _) (only parsing).
Notation dllseg_shift := (@DllPredicates.dllseg_shift _) (only parsing).
Notation dllseg_shift_rev := (@DllPredicates.dllseg_shift_rev _) (only parsing).
Notation store_dll := (@DllPredicates.store_dll _) (only parsing).

Section CheckedList.
Context {CEnv : CNotation.CEnv}.
Theorem dllseg_concat:
  forall
    {A : Type} (storeA : addr -> A -> Assertion)
    (x px y py z pz: addr) (l1 l2: list (DL_Node A)),
  dllseg storeA x px y py l1 ** dllseg storeA y py z pz l2 |--
  dllseg storeA x px z pz (l1 ++ l2).
Proof.
  intros.
  revert x px y py z pz l2. 
  induction l1 ; intros.
  + simpl.
    entailer!.
    destruct H. subst. reflexivity.
  + simpl.
    Intros x0.
    Exists x0. entailer!.
Qed.

Theorem dllseg_concat_swapped:
  forall
    {A : Type} (storeA : addr -> A -> Assertion)
    (x px y py z pz: addr) (l1 l2: list (DL_Node A)),
  dllseg storeA y py z pz l2 ** dllseg storeA x px y py l1 |--
  dllseg storeA x px z pz (l1 ++ l2).
Proof.
  intros.
  assert (dllseg storeA y py z pz l2 ** dllseg storeA x px y py l1 --||--
          dllseg storeA x px y py l1 ** dllseg storeA y py z pz l2) as Hreorder. {
    split.
    - cancel.
    - cancel.
  }
  rewrite Hreorder.
  apply dllseg_concat.
Qed.

Theorem dllseg_concat_swapped_tail:
  forall
    {A : Type} (storeA : addr -> A -> Assertion)
    (x px y py z pz: addr) (l1 l2: list (DL_Node A)) (R: Assertion),
  dllseg storeA y py z pz l2 ** (dllseg storeA x px y py l1 ** R) |--
  dllseg storeA x px z pz (l1 ++ l2) ** R.
Proof.
  intros.
  assert (dllseg storeA y py z pz l2 ** (dllseg storeA x px y py l1 ** R) --||--
          (dllseg storeA y py z pz l2 ** dllseg storeA x px y py l1) ** R) as Hreorder. {
    split.
    - cancel (dllseg storeA y py z pz l2).
      cancel (dllseg storeA x px y py l1).
      cancel R.
    - cancel (dllseg storeA y py z pz l2).
      cancel (dllseg storeA x px y py l1).
      cancel R.
  }
  rewrite Hreorder.
  sep_apply (dllseg_concat_swapped storeA x px y py z pz l1 l2).
  cancel.
Qed.

Theorem dllseg_split:
  forall 
    {A : Type} (storeA : addr -> A -> Assertion)
    (x px z pz: addr) (l1 l2: list (DL_Node A)),
  dllseg storeA x px z pz (l1 ++ l2) |--
  EX y py,dllseg storeA x px y py l1 ** dllseg storeA y py z pz l2.
Proof.
  intros.
  revert x px.
  induction l1 ; intros.
  + simpl.
    Exists x px.
    entailer!.
  + simpl.
    Intros z0.
    sep_apply IHl1.
    Intros y y0.
    Exists y y0 z0.
    entailer!.
Qed.

Theorem dllseg_shift_split:
  forall 
    {A : Type} (storeA : addr -> A -> Assertion)
    (px pz: addr) (l1 l2: list (DL_Node A)),
  dllseg_shift storeA px pz (l1 ++ l2) |--
  EX py ,dllseg_shift storeA px py l1 ** dllseg_shift storeA py pz l2.
Proof.
  intros.
  revert px.
  induction l1;intros.
  + simpl.
    Exists px;entailer!.
  + simpl.
    Intros x.
    sep_apply IHl1.
    Intros py.
    Exists py x.
    entailer!. 
Qed.

Theorem dllseg_shift_concat:
forall 
    {A : Type} (storeA : addr -> A -> Assertion)
    (px py pz: addr) (l1 l2: list (DL_Node A)),
    dllseg_shift storeA px py l1 ** dllseg_shift storeA py pz l2
    |--
    dllseg_shift storeA px pz (l1 ++ l2).
Proof.
  intros.
  revert px.
  induction l1;intros.
  + simpl.
    entailer!;destruct H;subst;reflexivity.
  + simpl.
    Intros x.
    Exists x.
    sep_apply (IHl1).
    entailer!.
Qed.


Theorem dllseg_shift_rev_split:
forall 
    {A : Type} (storeA : addr -> A -> Assertion)
    (x z: addr) (l1 l2: list (DL_Node A)),
  dllseg_shift_rev storeA x z (l1 ++ l2) |--
  EX y,dllseg_shift_rev storeA x y l1 ** dllseg_shift_rev storeA y z l2.
Proof.
  intros.
  revert x.
  induction l1;intros.
  + Exists x;simpl.
    entailer!.
  + simpl.
    Intros z0.
    sep_apply (IHl1 z0).
    Intros y;Exists y z0.
    entailer!.
Qed.

Theorem dllseg_shift_rev_concat:
forall 
    {A : Type} (storeA : addr -> A -> Assertion)
    (x y z: addr) (l1 l2: list (DL_Node A)),
    dllseg_shift_rev storeA x y l1 ** dllseg_shift_rev storeA y z l2 |--
    dllseg_shift_rev storeA x z (l1 ++ l2).
Proof.
  intros.
  revert x.
  induction l1;intros.
  + simpl.
    entailer!.
    subst;reflexivity.
  + simpl.
    Intros z0.
    Exists z0.
    entailer!.
Qed.


End CheckedList.

Module ListAddSpec_LowLevel.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
            {A: Type} (storeA: addr -> A -> Assertion)
            (x y u: addr) (a: A): Assertion :=
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> __) ** 
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> __) **
  storeA u a **
  &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y **
  &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> x.

Definition Post
            {A: Type} (storeA: addr -> A -> Assertion)
            (x y u: addr) (a: A): Assertion :=
  &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y **
  &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> u **
  dllseg_shift storeA x u ({| DLL.data := a; DLL.ptr := u |} :: nil).

End CheckedList.
End ListAddSpec_LowLevel.

Module ListAddSpec_ForStoreDLL.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr) (l: list (DL_Node A)) (a: A): Assertion :=
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> __) ** 
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> __) **
  storeA u a **
  store_dll storeA x l.

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr) (l: list (DL_Node A)) (a: A): Assertion :=
  store_dll storeA x ({| DLL.data := a; DLL.ptr := u |} :: l).

End CheckedList.
End ListAddSpec_ForStoreDLL.

Module ListDelSpec_ForStoreDLL.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr)
             (l1: list (DL_Node A)) (a: A) (l2: list (DL_Node A)): Assertion :=
  store_dll storeA x (l1 ++ {| DLL.data := a; DLL.ptr := u |} :: l2).

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr)
             (l1: list (DL_Node A)) (a: A) (l2: list (DL_Node A)): Assertion :=
  storeA u a **
  &(u # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> 0 **
  &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> 0 **
  store_dll storeA x (l1++l2).

End CheckedList.
End ListDelSpec_ForStoreDLL.

Module ListTailAddSpec_ForStoreDLL.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr) (l: list (DL_Node A)) (a: A): Assertion :=
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> __) ** 
  (EX __, &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> __) **
  storeA u a **
  store_dll storeA x l.

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr) (l: list (DL_Node A)) (a: A): Assertion :=
  store_dll storeA x (l ++ {| DLL.data := a; DLL.ptr := u |} :: nil).

End CheckedList.
End ListTailAddSpec_ForStoreDLL.

Module ListDelInitSpec_ForStoreDLL.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr)
             (l1: list (DL_Node A)) (a: A) (l2: list (DL_Node A)): Assertion :=
  store_dll storeA x (l1 ++ {| DLL.data := a; DLL.ptr := u |} :: l2).

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x u: addr)
             (l1: list (DL_Node A)) (a: A) (l2: list (DL_Node A)): Assertion :=
  storeA u a **
  &(u # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> u **
  &(u # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> u **
  store_dll storeA x (l1 ++ l2).

End CheckedList.
End ListDelInitSpec_ForStoreDLL.

Module ListInitSpec_ForStoreDLL.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x: addr): Assertion :=
  (EX __, &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> __) ** 
  (EX __, &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> __).

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x: addr): Assertion :=
  store_dll storeA x nil.

End CheckedList.
End ListInitSpec_ForStoreDLL.

Module Emptycheck.
Section CheckedList.
Context {CEnv : CNotation.CEnv}.

Definition Pre
             {A: Type} (storeA: addr -> A -> Assertion)
             (x: addr)(l: list (DL_Node A)): Assertion :=
  store_dll storeA x l.

Definition Post
             {A: Type} (storeA: addr -> A -> Assertion)
             (x: addr) (l: list (DL_Node A))(__return: Z): Assertion :=
  “ (l = nil /\ __return = 1) \/ (l <> nil /\ __return = 0) ” **
  store_dll storeA x l.

End CheckedList.
End Emptycheck.

Section CheckedList.
Context {CEnv : CNotation.CEnv}.
Definition store_pend_list_dll
    (sg: StableGlobVars) (x: addr) (l: list TaskID): Assertion :=
  EX l0: list (DL_Node TaskID),
    “ map DLL.data l0 = l ” &&
    store_dll
      (fun p (taskID: TaskID) =>
         “ p = &((sg.(g_taskCBArray) # "LosTaskCB" + taskID) ->ₛ "pendList") ” 
         && emp)
      x l0.

Lemma dllseg_to_dllseg_shift:
forall {A: Type} (storeA: addr -> A -> Assertion) (x px y py: addr) (l: list (DL_Node A)),
  dllseg storeA x px y py l **
  &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x 
  |--
  &(py # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y **
  dllseg_shift storeA px py l.
Proof.
  intros.
  revert x px.
  induction l;intros.
  + simpl;entailer!;destruct H;subst;reflexivity.
  + simpl.
    Intros z.
    subst.
    sep_apply (IHl z a.(ptr)).
    Exists a.(ptr).
    entailer!.
Qed.

Lemma dllseg_to_dllseg_shift_rev:
forall {A: Type} (storeA: addr -> A -> Assertion) (x px y py: addr) (l: list (DL_Node A)),
  dllseg storeA x px y py l **
  &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py
  |--
  dllseg_shift_rev storeA x y l **
  &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px.
Proof.
  intros.
  revert x px.
  induction l;intros.
  + simpl.
    entailer!.
    destruct H.
    subst.
    reflexivity.
  + simpl.
    Intros z.
    subst.
    sep_apply (IHl).
    Exists z.
    entailer!.
Qed.

Lemma dllseg_shift_to_dllseg:
forall {A: Type} (storeA: addr -> A -> Assertion) (px py y: addr) (l: list (DL_Node A)),
  &(py # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y **
  dllseg_shift storeA px py l
  |--
  EX x,
  dllseg storeA x px y py l **
  &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x 
.
Proof.
  intros.
  revert px.
  induction l;intros;simpl.
  + Exists y.
    entailer!.
    subst;reflexivity.
  + Intros x.
    sep_apply IHl.
    Intros z;Exists x z.
    entailer!.
Qed.

Lemma dllseg_shift_to_dllseg_swapped:
forall {A: Type} (storeA: addr -> A -> Assertion) (px py y: addr) (l: list (DL_Node A)),
  dllseg_shift storeA px py l **
  &(py # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y
  |--
  EX x,
  dllseg storeA x px y py l **
  &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x.
Proof.
  intros.
  sep_apply (dllseg_shift_to_dllseg (A := A) storeA px py y l).
  cancel.
Qed.

Lemma dllseg_shift_rev_to_dllseg:
forall {A: Type} (storeA: addr -> A -> Assertion) (x px y: addr) (l: list (DL_Node A)),
  dllseg_shift_rev storeA x y l **
  &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px
  |--
  EX py,
  dllseg storeA x px y py l **
  &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py.
Proof.
  intros.
  revert x px.
  induction l;intros;simpl.
  + Exists px.
    entailer!.
    subst;reflexivity.
  + Intros z.
    sep_apply (IHl z x).
    Intros py.
    Exists py z.
    entailer!.
Qed.

Lemma dllseg_shift_to_dllseg_shift_rev:
forall {A: Type} (storeA: addr -> A -> Assertion) (px y py: addr) (l: list (DL_Node A)),
  dllseg_shift storeA px py l **
  &(py # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> y **
  &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py 
  |--
  EX x,
  dllseg_shift_rev storeA x y l **
  &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x **
  &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px.
Proof.
  intros.
  revert px.
  induction l;intros;simpl.
  + entailer!.
    Exists y;subst;entailer!;reflexivity.
  + Intros x.
    sep_apply IHl.
    Intros x0.
    Exists x x0.
    entailer!.
Qed.


Lemma store_dll_shift_unfold:
forall {A: Type} (storeA: addr -> A -> Assertion)(x: addr) (l: list (DL_Node A)),
  store_dll storeA x l |--
  EX px: addr,
  &(px # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> x **
  &(x # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> px **
  dllseg_shift storeA x px l .
Proof.
  intros.
  unfold store_dll.
  Intros h pt.
  sep_apply (dllseg_to_dllseg_shift storeA h x x pt l).
  Exists pt.
  entailer!.
Qed.

Lemma store_dll_shift_rev_unfold:
forall {A: Type} (storeA: addr -> A -> Assertion)(x: addr) (l: list (DL_Node A)),
  store_dll storeA x l |--
  EX xn: addr ,
  &(x # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> xn **
  &(xn # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> x **
  dllseg_shift_rev storeA xn x l.
Proof.
  intros.
  unfold store_dll.
  Intros h pt.
  sep_apply (dllseg_to_dllseg_shift_rev storeA h x x pt l).
  Exists h.
  entailer!.
Qed.

Lemma dllseg_head_insert:
  forall (A: Type) (storeA: Z -> A -> Assertion) 
         (py y z x pt: Z) (a: A) (l: list (DL_Node A)),
    dllseg storeA z y x pt l **
    storeA y a **
    &(y # struct "LOS_DL_LIST" ->ₛ "pstPrev") # Ptr |-> py **
    &(y # struct "LOS_DL_LIST" ->ₛ "pstNext") # Ptr |-> z |--
    dllseg storeA y py x pt ((Build_DL_Node a y) :: l).
Proof.
    intros.
    simpl.
    Exists z.
    entailer!.
Qed.
End CheckedList.
