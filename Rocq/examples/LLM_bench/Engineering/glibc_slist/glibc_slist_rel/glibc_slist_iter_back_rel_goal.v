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
Require Import glibc_slist_iter_back_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module glibc_slist_clean_iter_back.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X ) ”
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
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "list"], i32)%ctype :=
  fun F =>
ALL B : Type,
ALL (cont: (((@list Z) * Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) ((glibc_slist_clean_iter_back_M (l1))) (cont)) X ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) (cont)) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.
End glibc_slist_clean_iter_back.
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
Module glibc_slist_clean_iter_back.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_back" ) ) Specs.glibc_slist_clean_iter_back.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_back" ) ) Specs.glibc_slist_clean_iter_back.high_level_spec.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "glibc_slist_clean_iter_back" ) ) Specs.glibc_slist_clean_iter_back.low_level_spec_aux.
End glibc_slist_clean_iter_back.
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

(*----- Function glibc_slist_clean_iter_back -----*)

Definition glibc_slist_clean_iter_back_safety_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_safety_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_back_safety_wit_3 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  (sll x_next l2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "sum" ) )) # Int  |-> retval)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
|--
  “ ((retval + v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + v )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  (sll x_next l2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "sum" ) )) # Int  |-> retval)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
|--
  “ ((retval + v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + v )) ”
).

Definition glibc_slist_clean_iter_back_safety_wit_3_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  (sll x_next l2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "sum" ) )) # Int  |-> retval)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
|--
  “ ((retval + v ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_back_safety_wit_3_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  (sll x_next l2 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "sum" ) )) # Int  |-> retval)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
|--
  “ ((INT_MIN) <= (retval + v )) ”
.

Definition glibc_slist_clean_iter_back_entail_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (sll x l1 )
|--
  EX (v: Z)  (ltail: (@list Z))  (x_next: Z) ,
  “ (range ltail ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X ) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next ltail )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : (range l1 )) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (l0))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (x_2)))) X ) ”
  &&  “ (range l0 ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : (range l1 )) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (l0))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (x_2)))) X )
.

Definition glibc_slist_clean_iter_back_entail_wit_1_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : (range l1 )) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (range l0 )
.

Definition glibc_slist_clean_iter_back_return_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  (sll x_next l2 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
|--
  EX (l2_2: (@list Z))  (r_2: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (r_2)))) X ) ”
  &&  “ ((retval + v ) = r_2) ”
  &&  (sll x l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (((@cons Z) (v) (l2))) ((retval + v ))))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_return_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (retval: Z) (l2: (@list Z)) (r: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH2 : (retval = r)) (PreH3 : (range ltail )) (PreH4 : (x <> 0)),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (((@cons Z) (v) (l2))) ((retval + v ))))) X )
.

Definition glibc_slist_clean_iter_back_return_wit_2 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (sll x l1 )
|--
  EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (0 = r) ”
  &&  (sll x l2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) ((@nil Z)) (0)))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_back_return_wit_2_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) ((@nil Z)) (0)))) X ) ”
.

Definition glibc_slist_clean_iter_back_return_wit_2_split_goal_spatial :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (range l1 )) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_iter_back_partial_solve_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (v: Z) (ltail: (@list Z)) (x_next: Z)  (PreH1 : (range ltail )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X )) (PreH3 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next ltail )
|--
  “ (range ltail ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X ) ”
  &&  “ (range ltail ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_back_M (ltail))) ((residual_prog_in_glibc_slist_clean_iter_back_M_call_1 (v)))) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll x_next ltail )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
.

(* Shallow FunAssertion specs for glibc_slist_clean_iter_back. *)
Definition glibc_slist_clean_iter_back_sig : FuncSig := ([ * struct "list"], i32)%ctype.

Definition glibc_slist_clean_iter_back_low_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_back_sig :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r)))) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.

Definition glibc_slist_clean_iter_back_high_level_spec : naive_C_Rules.Spec glibc_slist_clean_iter_back_sig :=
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

Definition glibc_slist_clean_iter_back_low_level_spec_aux : naive_C_Rules.Spec glibc_slist_clean_iter_back_sig :=
  fun F =>
ALL B : Type,
ALL (cont: (((@list Z) * Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], i32)%ctype
  (fun x =>
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) ((glibc_slist_clean_iter_back_M (l1))) (cont)) X ) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) (cont)) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
  F.

Definition glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  (“ (range l1 ) ”
  &&  (sll x l1 ))
|--
EX (X: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ (range l1_2 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1_2)) X ) ”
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

Definition glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (cont: (((@list Z) * Z) -> (@ MonadErr.M  unit B))) (X: (B -> (unit -> Prop))) (l1: (@list Z)) (x: Z) ,
  (“ (range l1 ) ”
  &&  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) ((glibc_slist_clean_iter_back_M (l1))) (cont)) X ) ”
  &&  (sll x l1 ))
|--
EX (X_2: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ (range l1_2 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_back_M (l1_2)) X_2 ) ”
  &&  (sll x l1_2 ))
  **
  (ALL (retval: Z),
  (EX (l2_2: (@list Z))  (r_2: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (r_2)))) X_2 ) ”
  &&  “ (retval = r_2) ”
  &&  (sll x l2_2 ))
  -*
  (EX (l2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) B) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (r))))) (cont)) X ) ”
  &&  “ (retval = r) ”
  &&  (sll x l2 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_iter_back_safety_wit_1 : glibc_slist_clean_iter_back_safety_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_safety_wit_2 : glibc_slist_clean_iter_back_safety_wit_2.
Axiom proof_of_glibc_slist_clean_iter_back_safety_wit_3 : glibc_slist_clean_iter_back_safety_wit_3.
Axiom proof_of_glibc_slist_clean_iter_back_entail_wit_1 : glibc_slist_clean_iter_back_entail_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_return_wit_1 : glibc_slist_clean_iter_back_return_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_return_wit_2 : glibc_slist_clean_iter_back_return_wit_2.
Axiom proof_of_glibc_slist_clean_iter_back_partial_solve_wit_1 : glibc_slist_clean_iter_back_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_back_low_level_spec_entail_high_level_spec.
Axiom proof_of_glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux : glibc_slist_clean_iter_back_low_level_spec_entail_low_level_spec_aux.

End VC_Correct.
