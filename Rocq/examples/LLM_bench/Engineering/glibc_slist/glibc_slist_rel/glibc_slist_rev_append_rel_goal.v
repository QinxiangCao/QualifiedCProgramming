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
Require Import glibc_slist_rev_append_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function glibc_slist_clean_rev_append -----*)

Definition glibc_slist_clean_rev_append_safety_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (sll y l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_rev_append_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_rev_append_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1_2) (l2_2))) (glibc_slist_clean_rev_append_M_loop_end)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_rev_append_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_rev_append_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_rev_append_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )
.

Definition glibc_slist_clean_rev_append_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) (x_2: Z) (l0: (@list Z)) (y_2: Z)  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y_2 l0 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "t" ) )) # Ptr  |-> y_2)
  **  (sll y l2 )
|--
  EX (l1_2: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1_2) (l2_2))) (glibc_slist_clean_rev_append_M_loop_end)) X ) ”
  &&  ((( &( "t" ) )) # Ptr  |->_)
  **  (sll y_2 l1_2 )
  **  (sll x l2_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l0) (((@cons Z) (x_2) (l2))))) (glibc_slist_clean_rev_append_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_rev_append_entail_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l0) (((@cons Z) (x_2) (l2))))) (glibc_slist_clean_rev_append_M_loop_end)) X )
.

Definition glibc_slist_clean_rev_append_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll y l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_rev_append_return_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l2)) X ) ”
.

Definition glibc_slist_clean_rev_append_return_wit_1_split_goal_spatial :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_rev_append_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y_2: Z) ,
  “ (l1 = ((@cons Z) (x_2) (l0))) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((glibc_slist_clean_rev_append_M_loop (l1) (l2))) (glibc_slist_clean_rev_append_M_loop_end)) X ) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (sll y_2 l0 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (sll y l2 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_rev_append. *)
Definition glibc_slist_clean_rev_append_sig : FuncSig := ([ * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_rev_append_low_level_spec : Spec glibc_slist_clean_rev_append_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_rev_append_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition glibc_slist_clean_rev_append_high_level_spec : Spec glibc_slist_clean_rev_append_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  ((sll retval ((@app Z) (((@rev Z) (l1))) (l2)) )))
  F.

Definition glibc_slist_clean_rev_append_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((sll x l1 )
  **  (sll y l2 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_rev_append_M (l1_2) (l2_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 ))
  **
  (ALL (retval: Z),
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 ))
  -*
  ((sll retval ((@app Z) (((@rev Z) (l1))) (l2)) )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_rev_append_safety_wit_1 : glibc_slist_clean_rev_append_safety_wit_1.
Axiom proof_of_glibc_slist_clean_rev_append_entail_wit_1 : glibc_slist_clean_rev_append_entail_wit_1.
Axiom proof_of_glibc_slist_clean_rev_append_entail_wit_2 : glibc_slist_clean_rev_append_entail_wit_2.
Axiom proof_of_glibc_slist_clean_rev_append_return_wit_1 : glibc_slist_clean_rev_append_return_wit_1.
Axiom proof_of_glibc_slist_clean_rev_append_partial_solve_wit_1 : glibc_slist_clean_rev_append_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_rev_append_low_level_spec_entail_high_level_spec : glibc_slist_clean_rev_append_low_level_spec_entail_high_level_spec.

End VC_Correct.
