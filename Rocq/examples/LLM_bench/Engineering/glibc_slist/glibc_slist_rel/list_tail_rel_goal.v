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
Require Import list_tail_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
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
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (v: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (v)))) X ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (x <> 0) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (v: Z) ,
  “ (l1 = ((@app Z) (l2) (((@cons Z) (v) ((@nil Z)))))) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
  F.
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
Module list_append_raw.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "list_append_raw" ) ) Specs.list_append_raw.low_level_spec_aux.
End list_append_raw.
Module list_tail.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "list_tail" ) ) Specs.list_tail.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "list_tail" ) ) Specs.list_tail.high_level_spec.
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

(*----- Function list_tail -----*)

Definition list_tail_safety_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X )) (PreH2 : (x <> 0)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition list_tail_safety_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X )) (PreH3 : (x <> 0)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ False ”
.

Definition list_tail_safety_wit_3 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH3 : (x_2 <> 0)) (PreH4 : (x <> 0)) (PreH5 : (x <> 0)),
  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition list_tail_entail_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X )) (PreH3 : (x <> 0)),
  (sll x l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1_2) (l2))) (list_tail_M_loop_end)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x x l1_2 )
  **  (sll x l2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X )) (PreH3 : (x <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop ((@nil Z)) (l1))) (list_tail_M_loop_end)) X ) ”
  &&  emp
).

Definition list_tail_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X )) (PreH3 : (x <> 0)),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop ((@nil Z)) (l1))) (list_tail_M_loop_end)) X )
.

Definition list_tail_entail_wit_2 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH4 : (x_2 <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x x_2 l1 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1_2) (l2_2))) (list_tail_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x y l1_2 )
  **  (sll y l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_3 >= INT_MIN)) (PreH3 : (y <> 0)) (PreH4 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH6 : (x_2 <> 0)) (PreH7 : (x <> 0)) (PreH8 : (x <> 0)),
  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x x_2 l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1_2) (l0))) (list_tail_M_loop_end)) X ) ”
  &&  “ (y <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sllseg x y l1_2 )
).

Definition list_tail_return_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH4 : (x_2 <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x x_2 l1 )
|--
  EX (l2_2: (@list Z))  (v: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (v)))) X ) ”
  &&  “ (x_2 <> 0) ”
  &&  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x x_2 l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH4 : (x_2 <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  (sll y l0 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l1) (x_3)))) X ) ”
  &&  emp
).

Definition list_tail_return_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH4 : (x_2 <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  (sll y l0 )
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l1) (x_3)))) X ) ”
.

Definition list_tail_return_wit_1_split_goal_spatial :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH4 : (x_2 <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  (sll y l0 )
|--
  TT && emp 
.

Definition list_tail_partial_solve_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (x: Z) (l1: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X )) (PreH2 : (x_2 <> 0)) (PreH3 : (x <> 0)) (PreH4 : (x <> 0)),
  (sllseg x x_2 l1 )
  **  (sll x_2 l2 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x_3) (l0))) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((list_tail_M_loop (l1) (l2))) (list_tail_M_loop_end)) X ) ”
  &&  “ (x_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((x_2)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x_2)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  (sllseg x x_2 l1 )
.

(* Shallow FunAssertion specs for list_tail. *)
Definition list_tail_sig : FuncSig := ([ * struct "list"],  * struct "list")%ctype.

Definition list_tail_low_level_spec : naive_C_Rules.Spec list_tail_sig :=
  fun F =>
ALL (X: (((@list Z) * Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1)) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (v: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2) (v)))) X ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
  F.

Definition list_tail_high_level_spec : naive_C_Rules.Spec list_tail_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  (“ (x <> 0) ”
  &&  (sll x l1 )))
  (fun x retval =>
  (EX (l2: (@list Z))  (v: Z) ,
  “ (l1 = ((@app Z) (l2) (((@cons Z) (v) ((@nil Z)))))) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
  F.

Definition list_tail_low_level_spec_aux : naive_C_Rules.Spec list_tail_sig :=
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

Definition list_tail_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  (“ (x <> 0) ”
  &&  (sll x l1 ))
|--
EX (X: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (list_tail_M (l1_2)) X ) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1_2 ))
  **
  (ALL (retval: Z),
  (EX (l2_2: (@list Z))  (v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (v_2)))) X ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  (sllseg x retval l2_2 ))
  -*
  (EX (l2: (@list Z))  (v: Z) ,
  “ (l1 = ((@app Z) (l2) (((@cons Z) (v) ((@nil Z)))))) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_list_tail_safety_wit_1 : list_tail_safety_wit_1.
Axiom proof_of_list_tail_safety_wit_2 : list_tail_safety_wit_2.
Axiom proof_of_list_tail_safety_wit_3 : list_tail_safety_wit_3.
Axiom proof_of_list_tail_entail_wit_1 : list_tail_entail_wit_1.
Axiom proof_of_list_tail_entail_wit_2 : list_tail_entail_wit_2.
Axiom proof_of_list_tail_return_wit_1 : list_tail_return_wit_1.
Axiom proof_of_list_tail_partial_solve_wit_1 : list_tail_partial_solve_wit_1.
Axiom proof_of_list_tail_low_level_spec_entail_high_level_spec : list_tail_low_level_spec_entail_high_level_spec.

End VC_Correct.
