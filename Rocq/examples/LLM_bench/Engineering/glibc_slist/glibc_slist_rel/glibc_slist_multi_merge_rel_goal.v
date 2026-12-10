From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_multi_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_multi_merge.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@Permutation Z) l4 ((@app Z) (((@app Z) (l1) (l2))) (l3)) ) ”
  &&  (sll retval l4 )))
  F.
End glibc_slist_clean_multi_merge.
Module list_append_raw.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (cont: ((@list Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((list_append_raw_M (l1) (l2))) (cont)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (cont)) X ) ”
  &&  (sll retval l3 )))
  F.
End list_append_raw.
Module list_tail.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (cont: (((@list Z) * Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) ((list_tail_M (l1))) (cont)) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (v: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (v))))) (cont)) X ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
  F.
End list_tail.
Module glibc_slist_clean_free.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (cont: (unit -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit B) ((glibc_slist_clean_free_M (l1))) (cont)) X ) ”
  &&  (sll x l1 )))
  (fun x (_ : unit) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit B) (((@Monad.ret ( MonadErr.M  unit) _ unit) (tt))) (cont)) X ) ”
  &&  emp))
  F.
End glibc_slist_clean_free.
Module free_list_node.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (d: Z),
ALL (n: Z),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (((&((x)  # "list" ->ₛ "data")) # Int  |-> d)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> n)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_list_node.
Module malloc_list_node.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> data0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)))
  F.
End malloc_list_node.
End Specs.

Module FnPtrSpec.
Module glibc_slist_clean_multi_merge.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_merge" ) ) Specs.glibc_slist_clean_multi_merge.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_merge" ) ) Specs.glibc_slist_clean_multi_merge.high_level_spec.
End glibc_slist_clean_multi_merge.
Module list_append_raw.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "list_append_raw" ) ) Specs.list_append_raw.low_level_spec_aux.
End list_append_raw.
Module list_tail.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "list_tail" ) ) Specs.list_tail.low_level_spec_aux.
End list_tail.
Module glibc_slist_clean_free.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_free" ) ) Specs.glibc_slist_clean_free.low_level_spec_aux.
End glibc_slist_clean_free.
Module free_list_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_node" ) ) Specs.free_list_node.default.
End free_list_node.
Module malloc_list_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_list_node" ) ) Specs.malloc_list_node.default.
End malloc_list_node.
End FnPtrSpec.

(*----- Function glibc_slist_clean_multi_merge -----*)

Definition glibc_slist_clean_multi_merge_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> 0)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x = 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> z)
  **  ((( &( "y" ) )) # Ptr  |-> 0)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_7 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> 0)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_8 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((( &( "take_y" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |-> x)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_9 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH2 : (cursor <> 0)) (PreH3 : (y <> 0)) (PreH4 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_10 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH2 : (cursor <> 0)) (PreH3 : (x <> 0)) (PreH4 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_11 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (y = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH3 : (cursor <> 0)) (PreH4 : (x <> 0)) (PreH5 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_12 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (y_2 = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH3 : (cursor <> 0)) (PreH4 : (y <> 0)) (PreH5 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_13 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (ty <> 0)) (PreH2 : (z <> 0)) (PreH3 : (y = 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_14 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (ty <> 0)) (PreH2 : (z <> 0)) (PreH3 : (y_2 = 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_15 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (ty <> 0)) (PreH2 : (y_2 <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (y <> 0)) (PreH6 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_16 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (ty <> 0)) (PreH2 : (y <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_17 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (y <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (z <> 0)) (PreH4 : (y = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_18 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (y_2 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (z <> 0)) (PreH4 : (y_2 = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_19 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (y_2 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (y_2 <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_20 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (y = 0)) (PreH2 : (ty <> 0)) (PreH3 : (y <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_21 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (ty = 0)) (PreH2 : (z <> 0)) (PreH3 : (y = 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_22 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (ty = 0)) (PreH2 : (z <> 0)) (PreH3 : (y_2 = 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_23 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (ty = 0)) (PreH2 : (y_2 <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (y <> 0)) (PreH6 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_24 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (ty = 0)) (PreH2 : (y <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_25 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (y_2 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (z <> 0)) (PreH4 : (y_2 = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_26 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (y = 0)) (PreH2 : (ty <> 0)) (PreH3 : (z <> 0)) (PreH4 : (y = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_27 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (ty = 0)) (PreH3 : (z <> 0)) (PreH4 : (y = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_28 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (ty = 0)) (PreH3 : (z <> 0)) (PreH4 : (y_2 = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_29 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y_2 = 0)) (PreH3 : (ty <> 0)) (PreH4 : (z <> 0)) (PreH5 : (y_2 = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (y <> 0)) (PreH9 : (x = 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_30 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y = 0)) (PreH3 : (ty <> 0)) (PreH4 : (z <> 0)) (PreH5 : (y = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (x <> 0)) (PreH9 : (x <> 0)),
  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_31 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (y <> 0)) (PreH5 : (ty <> 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_32 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (y_2 <> 0)) (PreH5 : (ty <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y_2)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_3)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_33 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (z <> 0)) (PreH7 : (y = 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_34 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (z <> 0)) (PreH7 : (y_2 = 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_35 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_36 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_37 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (y_2 = 0)) (PreH6 : (ty <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_2 = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (y <> 0)) (PreH12 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_38 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (y = 0)) (PreH6 : (ty <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)) (PreH12 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_39 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z = 0)) (PreH5 : (ty = 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y_2)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_3)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_40 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z = 0)) (PreH5 : (ty = 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "take_y" ) )) # Int  |-> ty)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ False ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_41 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z = 0)) (PreH5 : (ty = 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_42 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z = 0)) (PreH5 : (ty = 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y_2)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_3)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_43 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (y = 0)) (PreH6 : (ty <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)) (PreH12 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 0)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_44 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (y_2 = 0)) (PreH6 : (ty <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_2 = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (y <> 0)) (PreH12 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 0)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_45 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_46 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_47 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (z <> 0)) (PreH7 : (y_2 = 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  (sll y_2 l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_3)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_48 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty = 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH4 : (z <> 0)) (PreH5 : (ty = 0)) (PreH6 : (z <> 0)) (PreH7 : (y = 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> z)
  **  ((( &( "take_y" ) )) # Int  |-> 1)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
  **  ((( &( "z" ) )) # Ptr  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_49 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (y_2 <> 0)) (PreH5 : (ty <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y_2)
  **  ((( &( "take_y" ) )) # Int  |-> 0)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1_2 )
  **  ((( &( "y" ) )) # Ptr  |-> y_3)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_safety_wit_50 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (ty <> 0)) (PreH2 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH4 : (y <> 0)) (PreH5 : (ty <> 0)) (PreH6 : (y <> 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "take_y" ) )) # Int  |-> 0)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x_2 cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (sll z l4 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_merge_entail_wit_1_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg y y l1_2 )
  **  (sll y l2_2 )
  **  (sll 0 l3_2 )
  **  (sll z l4 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop ((@nil Z)) (l2) ((@nil Z)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  emp
).

Definition glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop ((@nil Z)) (l2) ((@nil Z)) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
.

Definition glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
|--
  “ (l1 = (@nil Z)) ”
.

Definition glibc_slist_clean_multi_merge_entail_wit_1_1_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_multi_merge_entail_wit_1_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x x l1_2 )
  **  (sll x l2_2 )
  **  (sll y l3_2 )
  **  (sll z l4 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop ((@nil Z)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_merge_entail_wit_1_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop ((@nil Z)) (l1) (l2) (l3))) (glibc_slist_clean_multi_merge_M_loop_end)) X )
.

Definition glibc_slist_clean_multi_merge_entail_wit_2_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z = 0)) (PreH6 : (ty = 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll z l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z = 0)) (PreH10 : (ty = 0)) (PreH11 : (y <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (x <> 0)) (PreH15 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) ((@nil Z)))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y_2 l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z = 0)) (PreH6 : (ty = 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_4 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_4 l1_3 )
  **  (sll y_4 l2_2 )
  **  (sll y_3 l3_2 )
  **  (sll z l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z = 0)) (PreH10 : (ty = 0)) (PreH11 : (y_2 <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (y <> 0)) (PreH15 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) ((@nil Z)))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_3 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_3 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (y = 0)) (PreH7 : (ty <> 0)) (PreH8 : (z <> 0)) (PreH9 : (y = 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (x <> 0)) (PreH13 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (y = 0)) (PreH11 : (ty <> 0)) (PreH12 : (z <> 0)) (PreH13 : (y = 0)) (PreH14 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH15 : (cursor <> 0)) (PreH16 : (x <> 0)) (PreH17 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y_2 l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_4 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (ty <> 0)) (PreH8 : (z <> 0)) (PreH9 : (y_2 = 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (y <> 0)) (PreH13 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_4 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_4 l1_3 )
  **  (sll y_4 l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (y_2 = 0)) (PreH11 : (ty <> 0)) (PreH12 : (z <> 0)) (PreH13 : (y_2 = 0)) (PreH14 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH15 : (cursor <> 0)) (PreH16 : (y <> 0)) (PreH17 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_3 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_5 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (ty = 0)) (PreH11 : (y <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (x <> 0)) (PreH15 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y_2 l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_6 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_4 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_4 l1_3 )
  **  (sll y_4 l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (ty = 0)) (PreH11 : (y_2 <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (y <> 0)) (PreH15 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_3 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_7 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_2 = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (y <> 0)) (PreH12 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_4 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_4 l1_3 )
  **  (sll y_4 l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (ty = 0)) (PreH11 : (z <> 0)) (PreH12 : (y_2 = 0)) (PreH13 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH14 : (cursor <> 0)) (PreH15 : (y <> 0)) (PreH16 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_3 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_8 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (z <> 0)) (PreH8 : (y = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)) (PreH12 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (ty = 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH9 : (z <> 0)) (PreH10 : (ty = 0)) (PreH11 : (z <> 0)) (PreH12 : (y = 0)) (PreH13 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH14 : (cursor <> 0)) (PreH15 : (x <> 0)) (PreH16 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y_2 l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_9 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (y_2 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_4 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_4 l1_3 )
  **  (sll y_4 l2_2 )
  **  (sll y_3 l3_2 )
  **  (sll z l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_3 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH9 : (y_2 <> 0)) (PreH10 : (ty <> 0)) (PreH11 : (y_2 <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (y <> 0)) (PreH15 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_3 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_10 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (y <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll z l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH8 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH9 : (y <> 0)) (PreH10 : (ty <> 0)) (PreH11 : (y <> 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (x <> 0)) (PreH15 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l0_2) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y_2 l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_11 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z = 0)) (PreH6 : (ty = 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y l1_2 )
  **  (sll y l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll z l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z = 0)) (PreH8 : (ty = 0)) (PreH9 : (y <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (x <> 0)) (PreH13 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_2 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z)) ,
  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (((@cons Z) (x_3) ((@nil Z)))) (l0) ((@nil Z)))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_12 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z = 0)) (PreH6 : (ty = 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_2 l1_3 )
  **  (sll y_2 l2_2 )
  **  (sll y_3 l3_2 )
  **  (sll z l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z = 0)) (PreH8 : (ty = 0)) (PreH9 : (y_2 <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (y <> 0)) (PreH13 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (y_2 <> 0) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (((@cons Z) (x_3) ((@nil Z)))) (l0) ((@nil Z)))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_2 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_13 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (y = 0)) (PreH7 : (ty <> 0)) (PreH8 : (z <> 0)) (PreH9 : (y = 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (x <> 0)) (PreH13 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_2 )
  **  (sll z l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = 0)) (PreH4 : (ty <> 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (y = 0)) (PreH9 : (ty <> 0)) (PreH10 : (z <> 0)) (PreH11 : (y = 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (x <> 0)) (PreH15 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_2 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (((@cons Z) (x_3) ((@nil Z)))) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 z l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_14 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (ty <> 0)) (PreH8 : (z <> 0)) (PreH9 : (y_2 = 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (y <> 0)) (PreH13 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_3 )
  **  (sll z l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = 0)) (PreH4 : (ty <> 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (y_2 = 0)) (PreH9 : (ty <> 0)) (PreH10 : (z <> 0)) (PreH11 : (y_2 = 0)) (PreH12 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH13 : (cursor <> 0)) (PreH14 : (y <> 0)) (PreH15 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (((@cons Z) (x_3) ((@nil Z)))) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 z l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_15 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_2 )
  **  (sll z l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (ty = 0)) (PreH9 : (y <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (x <> 0)) (PreH13 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_2 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (((@cons Z) (x_3) ((@nil Z)))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 z l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_16 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_3 )
  **  (sll z l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (ty = 0)) (PreH9 : (y_2 <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (y <> 0)) (PreH13 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (((@cons Z) (x_3) ((@nil Z)))) (l3) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 z l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_17 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_2 = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (y <> 0)) (PreH12 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_3 )
  **  (sll z l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll y_3 l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (ty = 0)) (PreH9 : (z <> 0)) (PreH10 : (y_2 = 0)) (PreH11 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH12 : (cursor <> 0)) (PreH13 : (y <> 0)) (PreH14 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (((@cons Z) (x_3) ((@nil Z)))) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 z l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_18 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (ty = 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH5 : (z <> 0)) (PreH6 : (ty = 0)) (PreH7 : (z <> 0)) (PreH8 : (y = 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)) (PreH12 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> z)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 z l1_2 )
  **  (sll z l2_2 )
  **  (sll y l3_2 )
  **  (sll y_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = 0)) (PreH4 : (ty = 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH7 : (z <> 0)) (PreH8 : (ty = 0)) (PreH9 : (z <> 0)) (PreH10 : (y = 0)) (PreH11 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH12 : (cursor <> 0)) (PreH13 : (x <> 0)) (PreH14 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  (sll y_2 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
|--
  EX (l1_2: (@list Z)) ,
  “ (z <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (((@cons Z) (x_3) ((@nil Z)))) ((@nil Z)) (l0))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (z <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 z l1_2 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_19 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z) (x_4: Z) (l0_2: (@list Z)) (y_4: Z)  (PreH1 : (y_4 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (y_2 <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (y_2 <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (y <> 0)) (PreH11 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y_2)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y_2 l1_3 )
  **  (sll y_2 l2_2 )
  **  (sll y_3 l3_2 )
  **  (sll z l4_2 )
  **  (sll x l1 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_3 = 0)) (PreH4 : (ty <> 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH7 : (y_2 <> 0)) (PreH8 : (ty <> 0)) (PreH9 : (y_2 <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (y <> 0)) (PreH13 : (x = 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll x l1 )
|--
  EX (l1_3: (@list Z)) ,
  “ (y_2 <> 0) ”
  &&  “ (l1 = (@nil Z)) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_3) (((@cons Z) (x_3) ((@nil Z)))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  (sllseg x_2 y_2 l1_3 )
).

Definition glibc_slist_clean_multi_merge_entail_wit_2_20 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z) (x_4: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (ty <> 0)) (PreH3 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH4 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH5 : (y <> 0)) (PreH6 : (ty <> 0)) (PreH7 : (y <> 0)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH9 : (cursor <> 0)) (PreH10 : (x <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z))  (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2_2) (l3_2) (l4_2))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x_2 y l1_2 )
  **  (sll y l2_2 )
  **  (sll y_2 l3_2 )
  **  (sll z l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (x_3: Z) (l0: (@list Z)) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_4 <= INT_MAX)) (PreH2 : (x_4 >= INT_MIN)) (PreH3 : (y_2 = 0)) (PreH4 : (ty <> 0)) (PreH5 : (l2 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH7 : (y <> 0)) (PreH8 : (ty <> 0)) (PreH9 : (y <> 0)) (PreH10 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH11 : (cursor <> 0)) (PreH12 : (x <> 0)) (PreH13 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_2 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sllseg x_2 cursor l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (((@cons Z) (x_3) ((@nil Z)))) (l0) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x_2 y l1_2 )
).

Definition glibc_slist_clean_multi_merge_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y_2 = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (y <> 0)) (PreH6 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4_2)) X ) ”
  &&  (sll x_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y_2 = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (y <> 0)) (PreH6 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4_2)) X ) ”
  &&  (sll x_2 l4_2 )
).

Definition glibc_slist_clean_multi_merge_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4_2)) X ) ”
  &&  (sll x_2 l4_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (y = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4_2)) X ) ”
  &&  (sll x_2 l4_2 )
).

Definition glibc_slist_clean_multi_merge_return_wit_3 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll z l4 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_merge_return_wit_3_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
.

Definition glibc_slist_clean_multi_merge_return_wit_3_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  TT && emp 
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (y <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (y <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (y <> 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll z l4 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (y_2 <> 0)) (PreH2 : (ty <> 0)) (PreH3 : (y_2 <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_3: Z) ,
  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll z l4 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (ty = 0)) (PreH3 : (z <> 0)) (PreH4 : (y = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_4 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (ty = 0)) (PreH3 : (z <> 0)) (PreH4 : (y_2 = 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_3: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_5 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (ty = 0)) (PreH3 : (y_2 <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_3: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_6 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (ty = 0)) (PreH3 : (y <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_7 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (y_2 = 0)) (PreH3 : (ty <> 0)) (PreH4 : (z <> 0)) (PreH5 : (y_2 = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (y <> 0)) (PreH9 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_3: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_8 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z <> 0)) (PreH2 : (y = 0)) (PreH3 : (ty <> 0)) (PreH4 : (z <> 0)) (PreH5 : (y = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (x <> 0)) (PreH9 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_9 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (ty = 0)) (PreH3 : (y_2 <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (y <> 0)) (PreH7 : (x = 0)),
  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_3: Z) ,
  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z = 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll z l4 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_10 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z)  (PreH1 : (z = 0)) (PreH2 : (ty = 0)) (PreH3 : (y <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)) (PreH7 : (x <> 0)),
  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
  **  (sll z l4 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z = 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll z l4 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_11 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH2 : (y <> 0)) (PreH3 : (ty <> 0)) (PreH4 : (y <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll z l4 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (y <> 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_12 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z)  (PreH1 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH2 : (y_2 <> 0)) (PreH3 : (ty <> 0)) (PreH4 : (y_2 <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_4: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_13 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (ty = 0)) (PreH4 : (z <> 0)) (PreH5 : (y = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (x <> 0)) (PreH9 : (x <> 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_14 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (ty = 0)) (PreH4 : (z <> 0)) (PreH5 : (y_2 = 0)) (PreH6 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH7 : (cursor <> 0)) (PreH8 : (y <> 0)) (PreH9 : (x = 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_4: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_15 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (ty = 0)) (PreH4 : (y_2 <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_4: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_16 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (ty = 0)) (PreH4 : (y <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_17 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (y_2 = 0)) (PreH4 : (ty <> 0)) (PreH5 : (z <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (y <> 0)) (PreH10 : (x = 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_4: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll y_2 l3 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_18 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l4 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z <> 0)) (PreH3 : (y = 0)) (PreH4 : (ty <> 0)) (PreH5 : (z <> 0)) (PreH6 : (y = 0)) (PreH7 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH8 : (cursor <> 0)) (PreH9 : (x <> 0)) (PreH10 : (x <> 0)),
  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l4 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ (ty <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y = 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll y l3 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_19 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (y: Z) (ty: Z) (l1_2: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y_2: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_3: Z)  (PreH1 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z = 0)) (PreH3 : (ty = 0)) (PreH4 : (y_2 <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (y <> 0)) (PreH8 : (x = 0)),
  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll cursor l2 )
  **  (sll z l4 )
  **  (sll x l1 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_4: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z = 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1_2) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (x = 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  (sll y_4 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0 )
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1_2 )
  **  (sll z l4 )
  **  (sll x l1 )
.

Definition glibc_slist_clean_multi_merge_partial_solve_wit_20 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (ty: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (l4: (@list Z)) (cursor: Z) (x_2: Z) (y: Z) (z: Z) (x_3: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l3 = ((@cons Z) (x_3) (l0)))) (PreH2 : (z = 0)) (PreH3 : (ty = 0)) (PreH4 : (y <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll cursor l2 )
  **  (sll z l4 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (l3 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (z = 0) ”
  &&  “ (ty = 0) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_multi_merge_M_loop (l1) (l2) (l3) (l4))) (glibc_slist_clean_multi_merge_M_loop_end)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x_2 cursor l1 )
  **  (sll z l4 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_multi_merge. *)
Definition glibc_slist_clean_multi_merge_sig : FuncSig := ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_multi_merge_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_merge_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )))
  F.

Definition glibc_slist_clean_multi_merge_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_merge_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@Permutation Z) l4 ((@app Z) (((@app Z) (l1) (l2))) (l3)) ) ”
  &&  (sll retval l4 )))
  F.

Definition glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z) ,
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) (l3_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_merge_M (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 )
  **  (sll z l3_2 ))
  **
  (ALL (retval: Z),
  (EX (l4_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4_2)) X ) ”
  &&  (sll retval l4_2 ))
  -*
  (EX (l4: (@list Z)) ,
  “ ((@Permutation Z) l4 ((@app Z) (((@app Z) (l1) (l2))) (l3)) ) ”
  &&  (sll retval l4 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_1 : glibc_slist_clean_multi_merge_safety_wit_1.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_2 : glibc_slist_clean_multi_merge_safety_wit_2.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_3 : glibc_slist_clean_multi_merge_safety_wit_3.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_4 : glibc_slist_clean_multi_merge_safety_wit_4.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_5 : glibc_slist_clean_multi_merge_safety_wit_5.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_6 : glibc_slist_clean_multi_merge_safety_wit_6.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_7 : glibc_slist_clean_multi_merge_safety_wit_7.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_8 : glibc_slist_clean_multi_merge_safety_wit_8.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_9 : glibc_slist_clean_multi_merge_safety_wit_9.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_10 : glibc_slist_clean_multi_merge_safety_wit_10.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_11 : glibc_slist_clean_multi_merge_safety_wit_11.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_12 : glibc_slist_clean_multi_merge_safety_wit_12.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_13 : glibc_slist_clean_multi_merge_safety_wit_13.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_14 : glibc_slist_clean_multi_merge_safety_wit_14.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_15 : glibc_slist_clean_multi_merge_safety_wit_15.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_16 : glibc_slist_clean_multi_merge_safety_wit_16.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_17 : glibc_slist_clean_multi_merge_safety_wit_17.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_18 : glibc_slist_clean_multi_merge_safety_wit_18.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_19 : glibc_slist_clean_multi_merge_safety_wit_19.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_20 : glibc_slist_clean_multi_merge_safety_wit_20.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_21 : glibc_slist_clean_multi_merge_safety_wit_21.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_22 : glibc_slist_clean_multi_merge_safety_wit_22.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_23 : glibc_slist_clean_multi_merge_safety_wit_23.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_24 : glibc_slist_clean_multi_merge_safety_wit_24.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_25 : glibc_slist_clean_multi_merge_safety_wit_25.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_26 : glibc_slist_clean_multi_merge_safety_wit_26.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_27 : glibc_slist_clean_multi_merge_safety_wit_27.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_28 : glibc_slist_clean_multi_merge_safety_wit_28.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_29 : glibc_slist_clean_multi_merge_safety_wit_29.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_30 : glibc_slist_clean_multi_merge_safety_wit_30.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_31 : glibc_slist_clean_multi_merge_safety_wit_31.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_32 : glibc_slist_clean_multi_merge_safety_wit_32.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_33 : glibc_slist_clean_multi_merge_safety_wit_33.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_34 : glibc_slist_clean_multi_merge_safety_wit_34.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_35 : glibc_slist_clean_multi_merge_safety_wit_35.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_36 : glibc_slist_clean_multi_merge_safety_wit_36.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_37 : glibc_slist_clean_multi_merge_safety_wit_37.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_38 : glibc_slist_clean_multi_merge_safety_wit_38.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_39 : glibc_slist_clean_multi_merge_safety_wit_39.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_40 : glibc_slist_clean_multi_merge_safety_wit_40.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_41 : glibc_slist_clean_multi_merge_safety_wit_41.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_42 : glibc_slist_clean_multi_merge_safety_wit_42.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_43 : glibc_slist_clean_multi_merge_safety_wit_43.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_44 : glibc_slist_clean_multi_merge_safety_wit_44.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_45 : glibc_slist_clean_multi_merge_safety_wit_45.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_46 : glibc_slist_clean_multi_merge_safety_wit_46.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_47 : glibc_slist_clean_multi_merge_safety_wit_47.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_48 : glibc_slist_clean_multi_merge_safety_wit_48.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_49 : glibc_slist_clean_multi_merge_safety_wit_49.
Axiom proof_of_glibc_slist_clean_multi_merge_safety_wit_50 : glibc_slist_clean_multi_merge_safety_wit_50.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_1_1 : glibc_slist_clean_multi_merge_entail_wit_1_1.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_1_2 : glibc_slist_clean_multi_merge_entail_wit_1_2.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_1 : glibc_slist_clean_multi_merge_entail_wit_2_1.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_2 : glibc_slist_clean_multi_merge_entail_wit_2_2.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_3 : glibc_slist_clean_multi_merge_entail_wit_2_3.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_4 : glibc_slist_clean_multi_merge_entail_wit_2_4.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_5 : glibc_slist_clean_multi_merge_entail_wit_2_5.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_6 : glibc_slist_clean_multi_merge_entail_wit_2_6.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_7 : glibc_slist_clean_multi_merge_entail_wit_2_7.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_8 : glibc_slist_clean_multi_merge_entail_wit_2_8.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_9 : glibc_slist_clean_multi_merge_entail_wit_2_9.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_10 : glibc_slist_clean_multi_merge_entail_wit_2_10.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_11 : glibc_slist_clean_multi_merge_entail_wit_2_11.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_12 : glibc_slist_clean_multi_merge_entail_wit_2_12.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_13 : glibc_slist_clean_multi_merge_entail_wit_2_13.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_14 : glibc_slist_clean_multi_merge_entail_wit_2_14.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_15 : glibc_slist_clean_multi_merge_entail_wit_2_15.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_16 : glibc_slist_clean_multi_merge_entail_wit_2_16.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_17 : glibc_slist_clean_multi_merge_entail_wit_2_17.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_18 : glibc_slist_clean_multi_merge_entail_wit_2_18.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_19 : glibc_slist_clean_multi_merge_entail_wit_2_19.
Axiom proof_of_glibc_slist_clean_multi_merge_entail_wit_2_20 : glibc_slist_clean_multi_merge_entail_wit_2_20.
Axiom proof_of_glibc_slist_clean_multi_merge_return_wit_1 : glibc_slist_clean_multi_merge_return_wit_1.
Axiom proof_of_glibc_slist_clean_multi_merge_return_wit_2 : glibc_slist_clean_multi_merge_return_wit_2.
Axiom proof_of_glibc_slist_clean_multi_merge_return_wit_3 : glibc_slist_clean_multi_merge_return_wit_3.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_1 : glibc_slist_clean_multi_merge_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_2 : glibc_slist_clean_multi_merge_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_3 : glibc_slist_clean_multi_merge_partial_solve_wit_3.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_4 : glibc_slist_clean_multi_merge_partial_solve_wit_4.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_5 : glibc_slist_clean_multi_merge_partial_solve_wit_5.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_6 : glibc_slist_clean_multi_merge_partial_solve_wit_6.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_7 : glibc_slist_clean_multi_merge_partial_solve_wit_7.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_8 : glibc_slist_clean_multi_merge_partial_solve_wit_8.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_9 : glibc_slist_clean_multi_merge_partial_solve_wit_9.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_10 : glibc_slist_clean_multi_merge_partial_solve_wit_10.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_11 : glibc_slist_clean_multi_merge_partial_solve_wit_11.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_12 : glibc_slist_clean_multi_merge_partial_solve_wit_12.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_13 : glibc_slist_clean_multi_merge_partial_solve_wit_13.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_14 : glibc_slist_clean_multi_merge_partial_solve_wit_14.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_15 : glibc_slist_clean_multi_merge_partial_solve_wit_15.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_16 : glibc_slist_clean_multi_merge_partial_solve_wit_16.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_17 : glibc_slist_clean_multi_merge_partial_solve_wit_17.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_18 : glibc_slist_clean_multi_merge_partial_solve_wit_18.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_19 : glibc_slist_clean_multi_merge_partial_solve_wit_19.
Axiom proof_of_glibc_slist_clean_multi_merge_partial_solve_wit_20 : glibc_slist_clean_multi_merge_partial_solve_wit_20.
Axiom proof_of_glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_merge_low_level_spec_entail_high_level_spec.

End VC_Correct.
