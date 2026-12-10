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
Require Import glibc_slist_iter_back_2_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_iter_back_2.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X ) ”
  &&  (sllseg x 0 l1 )))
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
  &&  (sllseg x 0 l1 )))
  (fun x retval =>
  (“ (retval = (list_sum (l1))) ”
  &&  (sll x l1 )))
  F.
End glibc_slist_clean_iter_back_2.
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
Module glibc_slist_clean_iter_back_2.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_back_2" ) ) Specs.glibc_slist_clean_iter_back_2.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_back_2" ) ) Specs.glibc_slist_clean_iter_back_2.high_level_spec.
End glibc_slist_clean_iter_back_2.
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

(*----- Function glibc_slist_clean_iter_back_2 -----*)

Definition glibc_slist_clean_iter_back_2_safety_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "prev" ) )) # Ptr  |->_)
  **  ((( &( "stop" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sllseg x 0 l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_2_safety_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "prev" ) )) # Ptr  |->_)
  **  ((( &( "stop" ) )) # Ptr  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sllseg x 0 l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_2_safety_wit_3 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x <> st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "prev" ) )) # Ptr  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "stop" ) )) # Ptr  |-> st)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  (sllseg x st l1_1 )
  **  (sll st ldone )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_2_safety_wit_4 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y = st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> st)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  “ ((s + v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + v )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y = st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> st)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  “ ((s + v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + v )) ”
).

Definition glibc_slist_clean_iter_back_2_safety_wit_4_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y = st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> st)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  “ ((s + v ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_back_2_safety_wit_4_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y = st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> st)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  “ ((INT_MIN) <= (s + v )) ”
.

Definition glibc_slist_clean_iter_back_2_safety_wit_5 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y = st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> node)
  **  ((( &( "sum" ) )) # Int  |-> (s + v ))
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_2_entail_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X )),
  (sllseg x 0 l1 )
|--
  EX (l1_1: (@list Z))  (ldone: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (0))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X ) ”
  &&  “ (range l1_1 ) ”
  &&  “ ((INT_MIN) <= 0) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x 0 l1_1 )
  **  (sll 0 ldone )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1) (0))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1) ((@nil Z))))))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_2_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X )),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1) (0))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1) ((@nil Z))))))) X )
.

Definition glibc_slist_clean_iter_back_2_entail_wit_2 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x <> st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
  **  (sll st ldone )
|--
  EX (lpre: (@list Z))  (l2_1: (@list Z))  (ldone_2: (@list Z))  (y: Z)  (v: Z)  (lrest: (@list Z)) ,
  “ (l2_1 = ((@cons Z) (v) (lrest))) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone_2))) (((@app Z) (lpre) (l2_1))) (s)))) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> st) ”
  &&  “ (range lpre ) ”
  &&  “ (range l2_1 ) ”
  &&  “ (range ((@app Z) (lpre) (l2_1)) ) ”
  &&  “ (range l1 ) ”
  &&  “ ((INT_MIN) <= s) ”
  &&  “ (s <= INT_MAX) ”
  &&  “ (glibc_slist_clean_iter_back_2_prev_case 0 lpre x x ) ”
  &&  (sllseg x x lpre )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x <> st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
|--
  EX (y: Z)  (v: Z)  (lrest: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (((@cons Z) (v) (lrest))) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) ((@nil Z)) (((@cons Z) (v) (lrest))))) (ldone))) (((@app Z) ((@nil Z)) (((@cons Z) (v) (lrest))))) (s)))) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> st) ”
  &&  “ (range (@nil Z) ) ”
  &&  “ (range ((@cons Z) (v) (lrest)) ) ”
  &&  “ (range ((@app Z) ((@nil Z)) (((@cons Z) (v) (lrest)))) ) ”
  &&  “ (range l1 ) ”
  &&  “ ((INT_MIN) <= s) ”
  &&  “ (s <= INT_MAX) ”
  &&  “ (glibc_slist_clean_iter_back_2_prev_case 0 (@nil Z) x x ) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
).

Definition glibc_slist_clean_iter_back_2_entail_wit_3 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (y <> st)) (PreH2 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH4 : (node <> 0)) (PreH5 : (x <> st)) (PreH6 : (range lpre )) (PreH7 : (range l2_1 )) (PreH8 : (range ((@app Z) (lpre) (l2_1)) )) (PreH9 : (range l1 )) (PreH10 : ((INT_MIN) <= s)) (PreH11 : (s <= INT_MAX)) (PreH12 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  EX (lpre_2: (@list Z))  (l2_1_2: (@list Z))  (ldone_2: (@list Z))  (y_2: Z)  (v_2: Z)  (lrest_2: (@list Z)) ,
  “ (l2_1_2 = ((@cons Z) (v_2) (lrest_2))) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1_2) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre_2) (l2_1_2))) (ldone_2))) (((@app Z) (lpre_2) (l2_1_2))) (s)))) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> st) ”
  &&  “ (range lpre_2 ) ”
  &&  “ (range l2_1_2 ) ”
  &&  “ (range ((@app Z) (lpre_2) (l2_1_2)) ) ”
  &&  “ (range l1 ) ”
  &&  “ ((INT_MIN) <= s) ”
  &&  “ (s <= INT_MAX) ”
  &&  “ (glibc_slist_clean_iter_back_2_prev_case node lpre_2 y x ) ”
  &&  (sllseg x y lpre_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  (sllseg y_2 st lrest_2 )
  **  (sll st ldone_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (y <> st)) (PreH4 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH6 : (node <> 0)) (PreH7 : (x <> st)) (PreH8 : (range lpre )) (PreH9 : (range l2_1 )) (PreH10 : (range ((@app Z) (lpre) (l2_1)) )) (PreH11 : (range l1 )) (PreH12 : ((INT_MIN) <= s)) (PreH13 : (s <= INT_MAX)) (PreH14 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
|--
  EX (lpre_2: (@list Z))  (y_2: Z)  (v_2: Z)  (lrest_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (((@cons Z) (v_2) (lrest_2))) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre_2) (((@cons Z) (v_2) (lrest_2))))) (ldone))) (((@app Z) (lpre_2) (((@cons Z) (v_2) (lrest_2))))) (s)))) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> st) ”
  &&  “ (range lpre_2 ) ”
  &&  “ (range ((@cons Z) (v_2) (lrest_2)) ) ”
  &&  “ (range ((@app Z) (lpre_2) (((@cons Z) (v_2) (lrest_2)))) ) ”
  &&  “ (range l1 ) ”
  &&  “ ((INT_MIN) <= s) ”
  &&  “ (s <= INT_MAX) ”
  &&  “ (glibc_slist_clean_iter_back_2_prev_case node lpre_2 y x ) ”
  &&  (sllseg x y lpre_2 )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  (sllseg y_2 st lrest_2 )
).

Definition glibc_slist_clean_iter_back_2_entail_wit_4 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (p = 0)) (PreH2 : (y = st)) (PreH3 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH5 : (node <> 0)) (PreH6 : (x <> st)) (PreH7 : (range lpre )) (PreH8 : (range l2_1 )) (PreH9 : (range ((@app Z) (lpre) (l2_1)) )) (PreH10 : (range l1 )) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  ((( &( "stop" ) )) # Ptr  |-> node)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  EX (ldone_2: (@list Z))  (v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (((@cons Z) (v_2) (ldone_2))) ((s + v ))))) X ) ”
  &&  “ (x <> 0) ”
  &&  ((( &( "node" ) )) # Ptr  |-> x)
  **  ((( &( "prev" ) )) # Ptr  |-> 0)
  **  ((( &( "stop" ) )) # Ptr  |-> x)
  **  (sll x ((@cons Z) (v_2) (ldone_2)) )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (p = 0)) (PreH4 : (y = st)) (PreH5 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH6 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH7 : (node <> 0)) (PreH8 : (x <> st)) (PreH9 : (range lpre )) (PreH10 : (range l2_1 )) (PreH11 : (range ((@app Z) (lpre) (l2_1)) )) (PreH12 : (range l1 )) (PreH13 : ((INT_MIN) <= s)) (PreH14 : (s <= INT_MAX)) (PreH15 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  EX (ldone_2: (@list Z))  (v_2: Z)  (y_2: Z) ,
  “ (x <> 0) ”
  &&  “ (p = 0) ”
  &&  “ (node = x) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (((@cons Z) (v_2) (ldone_2))) ((s + v ))))) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll y_2 ldone_2 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v_2)
).

Definition glibc_slist_clean_iter_back_2_entail_wit_5 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (p <> 0)) (PreH2 : (y = st)) (PreH3 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH5 : (node <> 0)) (PreH6 : (x <> st)) (PreH7 : (range lpre )) (PreH8 : (range l2_1 )) (PreH9 : (range ((@app Z) (lpre) (l2_1)) )) (PreH10 : (range l1 )) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "prev" ) )) # Ptr  |-> p)
  **  (sllseg x node lpre )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg y st lrest )
  **  (sll st ldone )
|--
  EX (l1_1: (@list Z))  (ldone_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) ((s + v )))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone_2)))))) X ) ”
  &&  “ (range l1_1 ) ”
  &&  “ ((INT_MIN) <= (s + v )) ”
  &&  “ ((s + v ) <= INT_MAX) ”
  &&  “ (range l1 ) ”
  &&  ((( &( "prev" ) )) # Ptr  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  (sllseg x node l1_1 )
  **  (sll node ldone_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (p: Z) (st: Z) (s: Z) (lpre: (@list Z)) (l2_1: (@list Z)) (ldone: (@list Z)) (y: Z) (v: Z) (lrest: (@list Z)) (node: Z)  (PreH1 : (p <> 0)) (PreH2 : (y = st)) (PreH3 : (l2_1 = ((@cons Z) (v) (lrest)))) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop2 (l2_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop2_cont (((@app Z) (((@app Z) (lpre) (l2_1))) (ldone))) (((@app Z) (lpre) (l2_1))) (s)))) X )) (PreH5 : (node <> 0)) (PreH6 : (x <> st)) (PreH7 : (range lpre )) (PreH8 : (range l2_1 )) (PreH9 : (range ((@app Z) (lpre) (l2_1)) )) (PreH10 : (range l1 )) (PreH11 : ((INT_MIN) <= s)) (PreH12 : (s <= INT_MAX)) (PreH13 : (glibc_slist_clean_iter_back_2_prev_case p lpre node x )),
  (sllseg y st lrest )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (lpre) ((s + v )))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (lpre) (((@cons Z) (v) (ldone)))))))) X ) ”
  &&  “ ((INT_MIN) <= (s + v )) ”
  &&  “ ((s + v ) <= INT_MAX) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_2_return_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x = st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
  **  (sll st ldone )
|--
  EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (s = r) ”
  &&  (sll x l2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x = st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (ldone) (s)))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_2_return_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x = st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (ldone) (s)))) X ) ”
.

Definition glibc_slist_clean_iter_back_2_return_wit_1_split_goal_spatial :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (st: Z) (s: Z) (l1_1: (@list Z)) (ldone: (@list Z))  (PreH1 : (x = st)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_2_M_loop1 (l1_1) (s))) ((glibc_slist_clean_iter_back_2_M_loop1_end (((@app Z) (l1_1) (ldone)))))) X )) (PreH3 : (range l1_1 )) (PreH4 : ((INT_MIN) <= s)) (PreH5 : (s <= INT_MAX)) (PreH6 : (range l1 )),
  (sllseg x st l1_1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_iter_back_2_return_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (ldone: (@list Z)) (v: Z) (sum: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (((@cons Z) (v) (ldone))) (sum)))) X )) (PreH2 : (x <> 0)),
  (sll x ((@cons Z) (v) (ldone)) )
|--
  EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (sum = r) ”
  &&  (sll x l2 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_iter_back_2. *)
Definition glibc_slist_clean_iter_back_2_sig : FuncSig := ([ * struct "list"], i32)%ctype.

Definition glibc_slist_clean_iter_back_2_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_back_2_sig :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1)) X ) ”
  &&  (sllseg x 0 l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.

Definition glibc_slist_clean_iter_back_2_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_back_2_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  (sllseg x 0 l1 )))
  (fun x retval =>
  (“ (retval = (list_sum (l1))) ”
  &&  (sll x l1 )))
  F.

Definition glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  (“ (range l1 ) ”
  &&  (sllseg x 0 l1 ))
|--
EX (X: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ (range l1_2 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_2_M (l1_2)) X ) ”
  &&  (sllseg x 0 l1_2 ))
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

Axiom proof_of_glibc_slist_clean_iter_back_2_safety_wit_1 : glibc_slist_clean_iter_back_2_safety_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_2_safety_wit_2 : glibc_slist_clean_iter_back_2_safety_wit_2.
Axiom proof_of_glibc_slist_clean_iter_back_2_safety_wit_3 : glibc_slist_clean_iter_back_2_safety_wit_3.
Axiom proof_of_glibc_slist_clean_iter_back_2_safety_wit_4 : glibc_slist_clean_iter_back_2_safety_wit_4.
Axiom proof_of_glibc_slist_clean_iter_back_2_safety_wit_5 : glibc_slist_clean_iter_back_2_safety_wit_5.
Axiom proof_of_glibc_slist_clean_iter_back_2_entail_wit_1 : glibc_slist_clean_iter_back_2_entail_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_2_entail_wit_2 : glibc_slist_clean_iter_back_2_entail_wit_2.
Axiom proof_of_glibc_slist_clean_iter_back_2_entail_wit_3 : glibc_slist_clean_iter_back_2_entail_wit_3.
Axiom proof_of_glibc_slist_clean_iter_back_2_entail_wit_4 : glibc_slist_clean_iter_back_2_entail_wit_4.
Axiom proof_of_glibc_slist_clean_iter_back_2_entail_wit_5 : glibc_slist_clean_iter_back_2_entail_wit_5.
Axiom proof_of_glibc_slist_clean_iter_back_2_return_wit_1 : glibc_slist_clean_iter_back_2_return_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_2_return_wit_2 : glibc_slist_clean_iter_back_2_return_wit_2.
Axiom proof_of_glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_back_2_low_level_spec_entail_high_level_spec.

End VC_Correct.
