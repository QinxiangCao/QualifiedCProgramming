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
Require Import glibc_slist_copy_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_copy.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun src =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X ) ”
  &&  (sll src l1 )))
  (fun src retval =>
  (EX (l2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * (@list Z))) (((@maketuple (@list Z) (@list Z)) (l2) (l3)))) X ) ”
  &&  (sll src l2 )
  **  (sll retval l3 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun src =>
  ((sll src l1 )))
  (fun src retval =>
  (EX (l2: (@list Z)) ,
  “ (glibc_slist_clean_copy_result l1 l2 ) ”
  &&  (sll src l1 )
  **  (sll retval l2 )))
  F.
End glibc_slist_clean_copy.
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
Module glibc_slist_clean_copy.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_copy" ) ) Specs.glibc_slist_clean_copy.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_copy" ) ) Specs.glibc_slist_clean_copy.high_level_spec.
End glibc_slist_clean_copy.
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

(*----- Function glibc_slist_clean_copy -----*)

Definition glibc_slist_clean_copy_safety_wit_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z)) (src: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X )),
  ((( &( "copy" ) )) # Ptr  |->_)
  **  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "dst" ) )) # Ptr  |->_)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (sll src l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_copy_safety_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "copy" ) )) # Ptr  |->_)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (sllseg src node l1 )
  **  (sll node l2 )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (sll dst l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_copy_safety_wit_3 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (l2 = ((@cons Z) (x) (l0)))) (PreH4 : (node <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "copy" ) )) # Ptr  |-> retval)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (sllseg src node l1 )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (sll dst l3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_copy_safety_wit_4 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_next = 0)) (PreH4 : (l2 = ((@cons Z) (x) (l0)))) (PreH5 : (node <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "copy" ) )) # Ptr  |-> retval)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (sllseg src node l1 )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (sll dst l3 )
|--
  “ False ”
.

Definition glibc_slist_clean_copy_entail_wit_1 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z)) (src: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X )),
  (sll src l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1_2) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  (sllseg src src l1_2 )
  **  (sll src l2 )
  **  (sll 0 l3 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop ((@nil Z)) (l1) ((@nil Z)))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_copy_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X )),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop ((@nil Z)) (l1) ((@nil Z)))) (glibc_slist_clean_copy_M_after_loop)) X )
.

Definition glibc_slist_clean_copy_entail_wit_2 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_next = 0)) (PreH4 : (l2 = ((@cons Z) (x) (l0)))) (PreH5 : (node <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg src node l1 )
  **  (sll dst l3 )
|--
  EX (lprefix: (@list Z))  (lrest: (@list Z))  (ldst: (@list Z))  (v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (ldst) (((@cons Z) (v) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X ) ”
  &&  “ (node <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (node <> 0) ”
  &&  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg src node lprefix )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y lrest )
  **  (sll dst ldst )
  **  (sll retval ((@cons Z) (v) ((@nil Z))) )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (x: Z) (l0: (@list Z)) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_next = 0)) (PreH4 : (l2 = ((@cons Z) (x) (l0)))) (PreH5 : (node <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (l3) (((@cons Z) (x) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (l1) (x) (l0)))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_copy_entail_wit_2_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (x: Z) (l0: (@list Z)) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_next = 0)) (PreH4 : (l2 = ((@cons Z) (x) (l0)))) (PreH5 : (node <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (l3) (((@cons Z) (x) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (l1) (x) (l0)))) X )
.

Definition glibc_slist_clean_copy_entail_wit_3 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l2: (@list Z)) (node: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z) (lprefix: (@list Z)) (lrest: (@list Z)) (v: Z) (retval_2: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X )) (PreH2 : (node <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (l2 = ((@cons Z) (x) (l0)))) (PreH8 : (node <> 0)),
  (sll retval_2 l3 )
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "copy" ) )) # Ptr  |-> retval)
  **  (sllseg src node lprefix )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y lrest )
|--
  EX (l1: (@list Z))  (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2_2) (l3_2))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  ((( &( "copy" ) )) # Ptr  |->_)
  **  (sllseg src y l1 )
  **  (sll y l2_2 )
  **  (sll retval_2 l3_2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l2: (@list Z)) (node: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z) (lprefix: (@list Z)) (lrest: (@list Z)) (v: Z) (l3: (@list Z))  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X )) (PreH4 : (node <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (retval_next = 0)) (PreH9 : (l2 = ((@cons Z) (x) (l0)))) (PreH10 : (node <> 0)),
  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg src node lprefix )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
|--
  EX (l1: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (lrest) (l3))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  (sllseg src y l1 )
).

Definition glibc_slist_clean_copy_return_wit_1 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z)  (PreH1 : (node = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  (sllseg src node l1 )
  **  (sll node l2 )
  **  (sll dst l3 )
|--
  EX (l2_2: (@list Z))  (l3_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * (@list Z))) (((@maketuple (@list Z) (@list Z)) (l2_2) (l3_2)))) X ) ”
  &&  (sll src l2_2 )
  **  (sll dst l3_2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z)  (PreH1 : (node = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  (sllseg src node l1 )
  **  (sll node l2 )
|--
  EX (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * (@list Z))) (((@maketuple (@list Z) (@list Z)) (l2_2) (l3)))) X ) ”
  &&  (sll src l2_2 )
).

Definition glibc_slist_clean_copy_partial_solve_wit_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z)  (PreH1 : (node <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  (sllseg src node l1 )
  **  (sll node l2 )
  **  (sll dst l3 )
|--
  EX (x: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (node <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg src node l1 )
  **  (sll dst l3 )
.

Definition glibc_slist_clean_copy_partial_solve_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (node: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x) (l0)))) (PreH2 : (node <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X )),
  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg src node l1 )
  **  (sll dst l3 )
|--
  “ (x = x) ”
  &&  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (node <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@early_result ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((@list Z) * (@list Z))) ((glibc_slist_clean_copy_M_loop (l1) (l2) (l3))) (glibc_slist_clean_copy_M_after_loop)) X ) ”
  &&  ((&((node)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll y l0 )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg src node l1 )
  **  (sll dst l3 )
.

Definition glibc_slist_clean_copy_partial_solve_wit_3 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (src: Z) (l2: (@list Z)) (node: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z) (retval: Z) (retval_next: Z) (lprefix: (@list Z)) (lrest: (@list Z)) (ldst: (@list Z)) (v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (ldst) (((@cons Z) (v) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X )) (PreH2 : (node <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (l2 = ((@cons Z) (x) (l0)))) (PreH8 : (node <> 0)),
  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg src node lprefix )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y lrest )
  **  (sll dst ldst )
  **  (sll retval ((@cons Z) (v) ((@nil Z))) )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (ldst) (((@cons Z) (v) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X ) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) ((@list Z) * (@list Z))) ((list_append_raw_M (ldst) (((@cons Z) (v) ((@nil Z)))))) ((residual_prog_in_glibc_slist_clean_copy_M_call_1 (lprefix) (v) (lrest)))) X ) ”
  &&  “ (node <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (l2 = ((@cons Z) (x) (l0))) ”
  &&  “ (node <> 0) ”
  &&  (sll dst ldst )
  **  (sll retval ((@cons Z) (v) ((@nil Z))) )
  **  ((&((node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg src node lprefix )
  **  ((&((node)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y lrest )
.

(* Shallow FunAssertion specs for glibc_slist_clean_copy. *)
Definition glibc_slist_clean_copy_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_copy_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_copy_sig :=
  fun F =>
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun src =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1)) X ) ”
  &&  (sll src l1 )))
  (fun src retval =>
  (EX (l2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * (@list Z))) (((@maketuple (@list Z) (@list Z)) (l2) (l3)))) X ) ”
  &&  (sll src l2 )
  **  (sll retval l3 )))
  F.

Definition glibc_slist_clean_copy_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_copy_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun src =>
  ((sll src l1 )))
  (fun src retval =>
  (EX (l2: (@list Z)) ,
  “ (glibc_slist_clean_copy_result l1 l2 ) ”
  &&  (sll src l1 )
  **  (sll retval l2 )))
  F.

Definition glibc_slist_clean_copy_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (src: Z) ,
  ((sll src l1 ))
|--
EX (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (glibc_slist_clean_copy_M (l1_2)) X ) ”
  &&  (sll src l1_2 ))
  **
  (ALL (retval: Z),
  (EX (l2_2: (@list Z))  (l3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * (@list Z))) (((@maketuple (@list Z) (@list Z)) (l2_2) (l3)))) X ) ”
  &&  (sll src l2_2 )
  **  (sll retval l3 ))
  -*
  (EX (l2: (@list Z)) ,
  “ (glibc_slist_clean_copy_result l1 l2 ) ”
  &&  (sll src l1 )
  **  (sll retval l2 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_copy_safety_wit_1 : glibc_slist_clean_copy_safety_wit_1.
Axiom proof_of_glibc_slist_clean_copy_safety_wit_2 : glibc_slist_clean_copy_safety_wit_2.
Axiom proof_of_glibc_slist_clean_copy_safety_wit_3 : glibc_slist_clean_copy_safety_wit_3.
Axiom proof_of_glibc_slist_clean_copy_safety_wit_4 : glibc_slist_clean_copy_safety_wit_4.
Axiom proof_of_glibc_slist_clean_copy_entail_wit_1 : glibc_slist_clean_copy_entail_wit_1.
Axiom proof_of_glibc_slist_clean_copy_entail_wit_2 : glibc_slist_clean_copy_entail_wit_2.
Axiom proof_of_glibc_slist_clean_copy_entail_wit_3 : glibc_slist_clean_copy_entail_wit_3.
Axiom proof_of_glibc_slist_clean_copy_return_wit_1 : glibc_slist_clean_copy_return_wit_1.
Axiom proof_of_glibc_slist_clean_copy_partial_solve_wit_1 : glibc_slist_clean_copy_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_copy_partial_solve_wit_2 : glibc_slist_clean_copy_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_copy_partial_solve_wit_3 : glibc_slist_clean_copy_partial_solve_wit_3.
Axiom proof_of_glibc_slist_clean_copy_low_level_spec_entail_high_level_spec : glibc_slist_clean_copy_low_level_spec_entail_high_level_spec.

End VC_Correct.
