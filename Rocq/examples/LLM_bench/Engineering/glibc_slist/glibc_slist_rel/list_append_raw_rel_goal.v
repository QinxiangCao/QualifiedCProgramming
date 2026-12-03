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
Require Import list_append_raw_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function list_append_raw -----*)

Definition list_append_raw_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  ((( &( "tail" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll x l1 )
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition list_append_raw_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )
  **  (sll y l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X ) ”
  &&  emp
).

Definition list_append_raw_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X )
.

Definition list_append_raw_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (x: Z) (y: Z) (retval: Z) (l2_2: (@list Z)) (v: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (v))))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X )) (PreH2 : (retval <> 0)) (PreH3 : (x <> 0)) (PreH4 : (x <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2_2 )
  **  (sll y l2 )
|--
  EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll x l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l2: (@list Z)) (x: Z) (y: Z) (retval: Z) (l2_2: (@list Z)) (v: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (v))))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X )) (PreH4 : (retval <> 0)) (PreH5 : (x <> 0)) (PreH6 : (x <> 0)),
  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (sllseg x retval l2_2 )
  **  (sll y l2 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (((@cons Z) (x_2) (l0)))) X ) ”
  &&  (sll y_2 l0 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
).

Definition list_append_raw_return_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll y l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
  &&  emp
).

Definition list_append_raw_return_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
.

Definition list_append_raw_return_wit_2_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition list_append_raw_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X )) (PreH2 : (x <> 0)) (PreH3 : (x <> 0)),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X ) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) (@list Z)) ((list_tail_M (l1))) ((residual_prog_in_list_append_raw_M_call_1 (l2)))) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (sll x l1 )
  **  (sll y l2 )
.

(* Shallow FunAssertion specs for list_append_raw. *)
Definition list_append_raw_sig : FuncSig := ([ * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition list_append_raw_low_level_spec : Spec list_append_raw_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition list_append_raw_high_level_spec : Spec list_append_raw_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  ((sll retval ((@app Z) (l1) (l2)) )))
  F.

Definition list_append_raw_low_level_spec_aux : Spec list_append_raw_sig :=
  fun F =>
ALL B : Type,
ALL (cont: ((@list Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((list_append_raw_M (l1) (l2))) (cont)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (cont)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition list_append_raw_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((sll x l1 )
  **  (sll y l2 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (list_append_raw_M (l1_2) (l2_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 ))
  **
  (ALL (retval: Z),
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 ))
  -*
  ((sll retval ((@app Z) (l1) (l2)) )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_list_append_raw_safety_wit_1 : list_append_raw_safety_wit_1.
Axiom proof_of_list_append_raw_entail_wit_1 : list_append_raw_entail_wit_1.
Axiom proof_of_list_append_raw_return_wit_1 : list_append_raw_return_wit_1.
Axiom proof_of_list_append_raw_return_wit_2 : list_append_raw_return_wit_2.
Axiom proof_of_list_append_raw_partial_solve_wit_1 : list_append_raw_partial_solve_wit_1.
Axiom proof_of_list_append_raw_low_level_spec_entail_high_level_spec : list_append_raw_low_level_spec_entail_high_level_spec.

End VC_Correct.
