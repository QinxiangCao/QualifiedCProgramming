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
Require Import glibc_slist_free_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function glibc_slist_clean_free -----*)

Definition glibc_slist_clean_free_safety_wit_1 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  ((( &( "next" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_free_entail_wit_1 :=
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X )),
  (sll x l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1_2))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  (sll x l1_2 )
) \/
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_free_entail_wit_1_split_goal_1 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X )),
  ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )
.

Definition glibc_slist_clean_free_entail_wit_2 :=
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll y l0 )
  **  ((( &( "next" ) )) # Ptr  |-> y)
|--
  EX (l1_2: (@list Z)) ,
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1_2))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  ((( &( "next" ) )) # Ptr  |->_)
  **  (sll y l1_2 )
) \/
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  TT && emp 
|--
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l0))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_free_entail_wit_2_split_goal_1 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z))  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l0))) (glibc_slist_clean_free_M_loop_end)) X )
.

Definition glibc_slist_clean_free_return_wit_1 :=
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp
) \/
(
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_free_return_wit_1_split_goal_1 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll x l1 )
|--
  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
.

Definition glibc_slist_clean_free_return_wit_1_split_goal_spatial :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll x l1 )
|--
  TT && emp 
.

Definition glibc_slist_clean_free_partial_solve_wit_1 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  (sll x l1 )
|--
  EX (x_2: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l1 = ((@cons Z) (x_2) (l0))) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
.

Definition glibc_slist_clean_free_partial_solve_wit_2 :=
forall (X: (unit -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (x_2: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l1 = ((@cons Z) (x_2) (l0)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X )),
  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
|--
  “ (l1 = ((@cons Z) (x_2) (l0))) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit unit) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ unit unit) ((glibc_slist_clean_free_M_loop (l1))) (glibc_slist_clean_free_M_loop_end)) X ) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (sll y l0 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_free. *)
Definition glibc_slist_clean_free_sig : FuncSig := ([ * struct "list"], void)%ctype.

Definition glibc_slist_clean_free_low_level_spec : Spec glibc_slist_clean_free_sig :=
  fun F =>
ALL (X: (unit -> (unit -> Prop))),
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (“ ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1)) X ) ”
  &&  (sll x l1 )))
  (fun x (_ : unit) =>
  (“ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp))
  F.

Definition glibc_slist_clean_free_high_level_spec : Spec glibc_slist_clean_free_sig :=
  fun F =>
ALL (l1: (@list Z)),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((sll x l1 )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.

Definition glibc_slist_clean_free_low_level_spec_aux : Spec glibc_slist_clean_free_sig :=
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

Definition glibc_slist_clean_free_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  ((sll x l1 ))
|--
EX (X: (unit -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ ((@safeExec unit unit) (@ATrue unit) (glibc_slist_clean_free_M (l1_2)) X ) ”
  &&  (sll x l1_2 ))
  **
  (  (“ ((@safeExec unit unit) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ unit) (tt)) X ) ”
  &&  emp)
  -*
  (TT && emp ))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_free_safety_wit_1 : glibc_slist_clean_free_safety_wit_1.
Axiom proof_of_glibc_slist_clean_free_entail_wit_1 : glibc_slist_clean_free_entail_wit_1.
Axiom proof_of_glibc_slist_clean_free_entail_wit_2 : glibc_slist_clean_free_entail_wit_2.
Axiom proof_of_glibc_slist_clean_free_return_wit_1 : glibc_slist_clean_free_return_wit_1.
Axiom proof_of_glibc_slist_clean_free_partial_solve_wit_1 : glibc_slist_clean_free_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_free_partial_solve_wit_2 : glibc_slist_clean_free_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_free_low_level_spec_entail_high_level_spec : glibc_slist_clean_free_low_level_spec_entail_high_level_spec.

End VC_Correct.
