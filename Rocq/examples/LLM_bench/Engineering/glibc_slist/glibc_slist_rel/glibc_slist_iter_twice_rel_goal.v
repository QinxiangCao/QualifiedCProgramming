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
Require Import glibc_slist_iter_twice_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_iter_twice.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (“ (retval = (list_sum (l1))) ”
  &&  (sll x l1 )))
  F.
End glibc_slist_clean_iter_twice.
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
Module glibc_slist_clean_iter_twice.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_twice" ) ) Specs.glibc_slist_clean_iter_twice.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_twice" ) ) Specs.glibc_slist_clean_iter_twice.high_level_spec.
End glibc_slist_clean_iter_twice.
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

(*----- Function glibc_slist_clean_iter_twice -----*)

Definition glibc_slist_clean_iter_twice_safety_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH2 : (range l1 )),
  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_3 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + x_3 )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + x_3 )) ”
).

Definition glibc_slist_clean_iter_twice_safety_wit_3_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_3_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((INT_MIN) <= (s + x_3 )) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_4 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_5 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
).

Definition glibc_slist_clean_iter_twice_safety_wit_5_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_5_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
.

Definition glibc_slist_clean_iter_twice_entail_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  (sll x l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x x l1_2 )
  **  (sll x l2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop ((@nil Z)) (l1) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_twice_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop ((@nil Z)) (l1) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X )
.

Definition glibc_slist_clean_iter_twice_entail_wit_2_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) (((s + x_3 ) + x_4 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y_2 l1_3 )
  **  (sll y_2 l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (y <> 0)) (PreH7 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH8 : (x_2 <> 0)) (PreH9 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH10 : (range l1 )),
  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l0_2) (((s + x_3 ) + x_4 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y_2 l1_3 )
).

Definition glibc_slist_clean_iter_twice_entail_wit_2_2 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : (x_2 <> 0)) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH5 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) ((s + x_3 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y l1_3 )
  **  (sll y l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_3 >= INT_MIN)) (PreH3 : (y = 0)) (PreH4 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH5 : (x_2 <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH7 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) ((@nil Z)) ((s + x_3 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y l1_3 )
).

Definition glibc_slist_clean_iter_twice_return_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (l2_2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (r)))) X ) ”
  &&  “ (s = r) ”
  &&  (sll x l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (s)))) X ) ”
  &&  (sll x l2_2 )
).

Definition glibc_slist_clean_iter_twice_partial_solve_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (x_2 <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
.

Definition glibc_slist_clean_iter_twice_partial_solve_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : (x_2 <> 0)) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH5 : (range l1 )),
  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_2: Z) ,
  “ (l0 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (y <> 0) ”
  &&  “ (l2 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (x_2 <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_iter_twice. *)
Definition glibc_slist_clean_iter_twice_sig : FuncSig := ([ * struct "list"], i32)%ctype.

Definition glibc_slist_clean_iter_twice_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_twice_sig :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.

Definition glibc_slist_clean_iter_twice_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_twice_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (“ (retval = (list_sum (l1))) ”
  &&  (sll x l1 )))
  F.

Definition glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  (“ (range l1 ) ”
  &&  (sll x l1 ))
|--
EX (X: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ (range l1_2 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1_2)) X ) ”
  &&  (sll x l1_2 ))
  **
  (ALL (retval: Z),
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 ))
  -*
  (“ (retval = (list_sum (l1))) ”
  &&  (sll x l1 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_1 : glibc_slist_clean_iter_twice_safety_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_2 : glibc_slist_clean_iter_twice_safety_wit_2.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_3 : glibc_slist_clean_iter_twice_safety_wit_3.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_4 : glibc_slist_clean_iter_twice_safety_wit_4.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_5 : glibc_slist_clean_iter_twice_safety_wit_5.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_1 : glibc_slist_clean_iter_twice_entail_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_2_1 : glibc_slist_clean_iter_twice_entail_wit_2_1.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_2_2 : glibc_slist_clean_iter_twice_entail_wit_2_2.
Axiom proof_of_glibc_slist_clean_iter_twice_return_wit_1 : glibc_slist_clean_iter_twice_return_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_1 : glibc_slist_clean_iter_twice_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_2 : glibc_slist_clean_iter_twice_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec.

End VC_Correct.
