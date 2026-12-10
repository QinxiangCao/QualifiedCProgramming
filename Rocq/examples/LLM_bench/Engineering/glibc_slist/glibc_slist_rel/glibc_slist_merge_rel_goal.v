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
Require Import glibc_slist_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_merge.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@Permutation Z) l3 ((@app Z) (l1) (l2)) ) ”
  &&  (sll retval l3 )))
  F.
End glibc_slist_clean_merge.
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
Module glibc_slist_clean_merge.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_merge" ) ) Specs.glibc_slist_clean_merge.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_merge" ) ) Specs.glibc_slist_clean_merge.high_level_spec.
End glibc_slist_clean_merge.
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

(*----- Function glibc_slist_clean_merge -----*)

Definition glibc_slist_clean_merge_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "cursor" ) )) # Ptr  |->_)
  **  ((( &( "head" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll x l1 )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_merge_safety_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH2 : (cursor <> 0)) (PreH3 : (x <> 0)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cursor" ) )) # Ptr  |-> cursor)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  (sllseg head cursor l1 )
  **  (sll cursor l2 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_merge_safety_wit_3 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z) (x_3: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0_2)))) (PreH2 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH3 : (y <> 0)) (PreH4 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH5 : (cursor <> 0)) (PreH6 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cursor" ) )) # Ptr  |-> y)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  (sllseg head cursor l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_merge_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1_2) (l2_2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x x l1_2 )
  **  (sll x l2_2 )
  **  (sll y l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop ((@nil Z)) (l1) (l2))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_merge_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop ((@nil Z)) (l1) (l2))) (glibc_slist_clean_merge_M_after_loop)) X )
.

Definition glibc_slist_clean_merge_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z) (x_3: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH4 : (y <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "node" ) )) # Ptr  |-> y)
  **  (sllseg head cursor l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1_2) (l2_2) (l3_2))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg head y_3 l1_2 )
  **  (sll y_3 l2_2 )
  **  (sll y_2 l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (x_3: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_2 <= INT_MAX)) (PreH2 : (x_3 <= INT_MAX)) (PreH3 : (x_2 >= INT_MIN)) (PreH4 : (x_3 >= INT_MIN)) (PreH5 : (y_2 <> 0)) (PreH6 : (l2 = ((@cons Z) (x_3) (l0_2)))) (PreH7 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH8 : (y <> 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1_2) (l0_2) (l0))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg head y_2 l1_2 )
).

Definition glibc_slist_clean_merge_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH3 : (cursor <> 0)) (PreH4 : (x <> 0)),
  (sllseg head cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll head l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH3 : (cursor <> 0)) (PreH4 : (x <> 0)),
  (sllseg head cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll head l3_2 )
).

Definition glibc_slist_clean_merge_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z) (x_3: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0_2)))) (PreH3 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH4 : (y <> 0)) (PreH5 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH6 : (cursor <> 0)) (PreH7 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll head l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z) (x_3: Z) (l0_2: (@list Z)) (y_3: Z)  (PreH1 : (x_2 <= INT_MAX)) (PreH2 : (x_3 <= INT_MAX)) (PreH3 : (x_2 >= INT_MIN)) (PreH4 : (x_3 >= INT_MIN)) (PreH5 : (y_3 = 0)) (PreH6 : (l2 = ((@cons Z) (x_3) (l0_2)))) (PreH7 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH8 : (y <> 0)) (PreH9 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH10 : (cursor <> 0)) (PreH11 : (x <> 0)),
  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll head l3_2 )
).

Definition glibc_slist_clean_merge_return_wit_3 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll y l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_merge_return_wit_3_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
.

Definition glibc_slist_clean_merge_return_wit_3_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_merge_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH3 : (cursor <> 0)) (PreH4 : (x <> 0)),
  (sllseg head cursor l1 )
  **  (sll cursor l2 )
  **  (sll y l3 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l3 = ((@cons Z) (x_2) (l0))) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
  **  (sll cursor l2 )
.

Definition glibc_slist_clean_merge_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (cursor: Z) (head: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l3 = ((@cons Z) (x_2) (l0)))) (PreH2 : (y <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X )) (PreH4 : (cursor <> 0)) (PreH5 : (x <> 0)),
  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
  **  (sll cursor l2 )
|--
  EX (x_3: Z)  (l0_2: (@list Z))  (y_3: Z) ,
  “ (l2 = ((@cons Z) (x_3) (l0_2))) ”
  &&  “ (l3 = ((@cons Z) (x_2) (l0))) ”
  &&  “ (y <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result (@list Z) (@list Z)) (@list Z)) ((glibc_slist_clean_merge_M_loop (l1) (l2) (l3))) (glibc_slist_clean_merge_M_after_loop)) X ) ”
  &&  “ (cursor <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((cursor)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  (sll y_3 l0_2 )
  **  ((&((cursor)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sllseg head cursor l1 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_merge. *)
Definition glibc_slist_clean_merge_sig : FuncSig := ([ * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_merge_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_merge_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition glibc_slist_clean_merge_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_merge_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@Permutation Z) l3 ((@app Z) (l1) (l2)) ) ”
  &&  (sll retval l3 )))
  F.

Definition glibc_slist_clean_merge_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((sll x l1 )
  **  (sll y l2 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_merge_M (l1_2) (l2_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 ))
  **
  (ALL (retval: Z),
  (EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll retval l3_2 ))
  -*
  (EX (l3: (@list Z)) ,
  “ ((@Permutation Z) l3 ((@app Z) (l1) (l2)) ) ”
  &&  (sll retval l3 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_merge_safety_wit_1 : glibc_slist_clean_merge_safety_wit_1.
Axiom proof_of_glibc_slist_clean_merge_safety_wit_2 : glibc_slist_clean_merge_safety_wit_2.
Axiom proof_of_glibc_slist_clean_merge_safety_wit_3 : glibc_slist_clean_merge_safety_wit_3.
Axiom proof_of_glibc_slist_clean_merge_entail_wit_1 : glibc_slist_clean_merge_entail_wit_1.
Axiom proof_of_glibc_slist_clean_merge_entail_wit_2 : glibc_slist_clean_merge_entail_wit_2.
Axiom proof_of_glibc_slist_clean_merge_return_wit_1 : glibc_slist_clean_merge_return_wit_1.
Axiom proof_of_glibc_slist_clean_merge_return_wit_2 : glibc_slist_clean_merge_return_wit_2.
Axiom proof_of_glibc_slist_clean_merge_return_wit_3 : glibc_slist_clean_merge_return_wit_3.
Axiom proof_of_glibc_slist_clean_merge_partial_solve_wit_1 : glibc_slist_clean_merge_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_merge_partial_solve_wit_2 : glibc_slist_clean_merge_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_merge_low_level_spec_entail_high_level_spec : glibc_slist_clean_merge_low_level_spec_entail_high_level_spec.

End VC_Correct.
