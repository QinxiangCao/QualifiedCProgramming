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
Require Import glibc_slist_multi_rev_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_multi_rev.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X ) ”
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
  ((sll retval ((@app Z) (((@rev Z) (l2))) (((@rev Z) (l1)))) )))
  F.
End glibc_slist_clean_multi_rev.
Module rev_append_local.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as src), (_ as dst)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '((_ as src), (_ as dst)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL B : Type,
ALL (cont: ((@list Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as src), (_ as dst)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((rev_append_local_M (l1) (l2))) (cont)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '((_ as src), (_ as dst)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (cont)) X ) ”
  &&  (sll retval l3 )))
  F.
End rev_append_local.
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
Module glibc_slist_clean_multi_rev.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_rev" ) ) Specs.glibc_slist_clean_multi_rev.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_multi_rev" ) ) Specs.glibc_slist_clean_multi_rev.high_level_spec.
End glibc_slist_clean_multi_rev.
Module rev_append_local.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "rev_append_local" ) ) Specs.rev_append_local.low_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "rev_append_local" ) ) Specs.rev_append_local.low_level_spec_aux.
End rev_append_local.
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

(*----- Function rev_append_local -----*)

Definition rev_append_local_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  ((( &( "node" ) )) # Ptr  |->_)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (sll src l1 )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (sll dst l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rev_append_local_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X )),
  (sll src l1 )
  **  (sll dst l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1_2) (l2_2))) (rev_append_local_M_loop_end)) X ) ”
  &&  (sll src l1_2 )
  **  (sll dst l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X ) ”
  &&  emp
).

Definition rev_append_local_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )
.

Definition rev_append_local_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z) (x: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l1 = ((@cons Z) (x) (l0)))) (PreH2 : (src <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  ((&((src)  # "list" ->ₛ "next")) # Ptr  |-> dst)
  **  (sll y l0 )
  **  ((&((src)  # "list" ->ₛ "data")) # Int  |-> x)
  **  ((( &( "node" ) )) # Ptr  |-> src)
  **  (sll dst l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1_2) (l2_2))) (rev_append_local_M_loop_end)) X ) ”
  &&  ((( &( "node" ) )) # Ptr  |->_)
  **  (sll y l1_2 )
  **  (sll src l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (x: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x) (l0)))) (PreH2 : (src <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l0) (((@cons Z) (x) (l2))))) (rev_append_local_M_loop_end)) X ) ”
  &&  emp
).

Definition rev_append_local_entail_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (x: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x) (l0)))) (PreH2 : (src <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l0) (((@cons Z) (x) (l2))))) (rev_append_local_M_loop_end)) X )
.

Definition rev_append_local_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z)  (PreH1 : (src = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  (sll src l1 )
  **  (sll dst l2 )
|--
  EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll dst l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z)  (PreH1 : (src = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  (sll src l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
  &&  emp
).

Definition rev_append_local_return_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z)  (PreH1 : (src = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  (sll src l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
.

Definition rev_append_local_return_wit_1_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z)  (PreH1 : (src = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  (sll src l1 )
|--
  TT && emp 
.

Definition rev_append_local_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z)  (PreH1 : (src <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X )),
  (sll src l1 )
  **  (sll dst l2 )
|--
  EX (x: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l1 = ((@cons Z) (x) (l0))) ”
  &&  “ (src <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ MretTy (@list Z)) ((rev_append_local_M_loop (l1) (l2))) (rev_append_local_M_loop_end)) X ) ”
  &&  ((&((src)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((src)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (sll dst l2 )
.

(*----- Function glibc_slist_clean_multi_rev -----*)

Definition glibc_slist_clean_multi_rev_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X )),
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll x l1 )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_multi_rev_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X ) ”
  &&  (sll x l1 )
  **  (sll 0 (@nil Z) )
  **  (sll y l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_rev_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X )
.

Definition glibc_slist_clean_multi_rev_return_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X )),
  (sll retval l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll retval l3_2 )
.

Definition glibc_slist_clean_multi_rev_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X )),
  (sll x l1 )
  **  (sll 0 (@nil Z) )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((rev_append_local_M (l1) ((@nil Z)))) ((rev_append_local_M (l2)))) X ) ”
  &&  (sll x l1 )
  **  (sll 0 (@nil Z) )
  **  (sll y l2 )
.

Definition glibc_slist_clean_multi_rev_partial_solve_wit_2_pure :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (x: Z) (y: Z) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((rev_append_local_M (l2)))) X )),
  (sll retval l3 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l2) (l3)) X ) ”
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (x: Z) (y: Z) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((rev_append_local_M (l2)))) X )),
  (sll retval l3 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l2) (l3)) X ) ”
).

Definition glibc_slist_clean_multi_rev_partial_solve_wit_2_pure_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (x: Z) (y: Z) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((rev_append_local_M (l2)))) X )),
  (sll retval l3 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l2) (l3)) X ) ”
.

Definition glibc_slist_clean_multi_rev_partial_solve_wit_2_aux :=
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (y: Z) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((rev_append_local_M (l2)))) X )),
  (sll retval l3 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l2) (l3)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) ((rev_append_local_M (l2)))) X ) ”
  &&  (sll y l2 )
  **  (sll retval l3 )
.

Definition glibc_slist_clean_multi_rev_partial_solve_wit_2 := glibc_slist_clean_multi_rev_partial_solve_wit_2_pure -> glibc_slist_clean_multi_rev_partial_solve_wit_2_aux.

(* Shallow FunAssertion specs for glibc_slist_clean_multi_rev. *)
Definition glibc_slist_clean_multi_rev_sig : FuncSig := ([ * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_multi_rev_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_rev_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition glibc_slist_clean_multi_rev_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_multi_rev_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((sll retval ((@app Z) (((@rev Z) (l2))) (((@rev Z) (l1)))) )))
  F.

Definition glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((sll x l1 )
  **  (sll y l2 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1_2) (l2_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 ))
  **
  (ALL (retval: Z),
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 ))
  -*
  ((sll retval ((@app Z) (((@rev Z) (l2))) (((@rev Z) (l1)))) )))
.

(* Shallow FunAssertion specs for rev_append_local. *)
Definition rev_append_local_sig : FuncSig := ([ * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition rev_append_local_low_level_spec : naive_C_Rules.Spec rev_append_local_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as src), (_ as dst)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '((_ as src), (_ as dst)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition rev_append_local_low_level_spec_aux : naive_C_Rules.Spec rev_append_local_sig :=
  fun F =>
ALL B : Type,
ALL (cont: ((@list Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as src), (_ as dst)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((rev_append_local_M (l1) (l2))) (cont)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '((_ as src), (_ as dst)) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (cont)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition rev_append_local_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (cont: ((@list Z) -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (src: Z) (dst: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((rev_append_local_M (l1) (l2))) (cont)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 ))
|--
EX (X_2: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1_2) (l2_2)) X_2 ) ”
  &&  (sll src l1_2 )
  **  (sll dst l2_2 ))
  **
  (ALL (retval: Z),
  (EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X_2 ) ”
  &&  (sll retval l3_2 ))
  -*
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (cont)) X ) ”
  &&  (sll retval l3 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_rev_append_local_safety_wit_1 : rev_append_local_safety_wit_1.
Axiom proof_of_rev_append_local_entail_wit_1 : rev_append_local_entail_wit_1.
Axiom proof_of_rev_append_local_entail_wit_2 : rev_append_local_entail_wit_2.
Axiom proof_of_rev_append_local_return_wit_1 : rev_append_local_return_wit_1.
Axiom proof_of_rev_append_local_partial_solve_wit_1 : rev_append_local_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_multi_rev_safety_wit_1 : glibc_slist_clean_multi_rev_safety_wit_1.
Axiom proof_of_glibc_slist_clean_multi_rev_entail_wit_1 : glibc_slist_clean_multi_rev_entail_wit_1.
Axiom proof_of_glibc_slist_clean_multi_rev_return_wit_1 : glibc_slist_clean_multi_rev_return_wit_1.
Axiom proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_1 : glibc_slist_clean_multi_rev_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_2_pure : glibc_slist_clean_multi_rev_partial_solve_wit_2_pure.
Axiom proof_of_glibc_slist_clean_multi_rev_partial_solve_wit_2 : glibc_slist_clean_multi_rev_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_rev_low_level_spec_entail_high_level_spec.
Axiom proof_of_rev_append_local_low_level_spec_entail_low_level_spec_aux : rev_append_local_low_level_spec_entail_low_level_spec_aux.

End VC_Correct.
