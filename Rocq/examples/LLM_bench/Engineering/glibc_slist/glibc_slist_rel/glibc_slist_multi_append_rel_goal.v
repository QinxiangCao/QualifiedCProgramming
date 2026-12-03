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
Require Import glibc_slist_multi_append_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function glibc_slist_clean_multi_append -----*)

Definition glibc_slist_clean_multi_append_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_append_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X )
.

Definition glibc_slist_clean_multi_append_entail_wit_2 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z)) (z: Z) (retval: Z) (l3_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X )),
  (sll retval l3_2 )
  **  (sll z l3 )
|--
  EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X ) ”
  &&  (sll retval l4 )
  **  (sll z l3 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z)) (l3_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l3_2) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_append_entail_wit_2_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z)) (l3_2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l3_2) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X )
.

Definition glibc_slist_clean_multi_append_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X )),
  (sll retval l3 )
|--
  EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_multi_append_return_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X )
.

Definition glibc_slist_clean_multi_append_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X )),
  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) ((residual_prog_in_glibc_slist_clean_multi_append_M_call_1 (l3)))) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )
.

Definition glibc_slist_clean_multi_append_partial_solve_wit_2 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z)) (z: Z) (retval: Z) (l4: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X )),
  (sll retval l4 )
  **  (sll z l3 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l4) (l3))) (residual_prog_in_glibc_slist_clean_multi_append_M_call_2)) X ) ”
  &&  (sll retval l4 )
  **  (sll z l3 )
.

(* Shallow FunAssertion specs for glibc_slist_clean_multi_append. *)
Definition glibc_slist_clean_multi_append_sig : FuncSig := ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype.

Definition glibc_slist_clean_multi_append_low_level_spec : Spec glibc_slist_clean_multi_append_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, (y, z)) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_append_M (l1) (l2) (l3)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '(x, (y, z)) retval =>
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 )))
  F.

Definition glibc_slist_clean_multi_append_high_level_spec : Spec glibc_slist_clean_multi_append_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
ALL (l3: (@list Z)),
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, (y, z)) =>
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 )))
  (fun '(x, (y, z)) retval =>
  ((sll retval ((@app Z) (((@app Z) (l1) (l2))) (l3)) )))
  F.

Definition glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (l3: (@list Z)) (x: Z) (y: Z) (z: Z) ,
  ((sll x l1 )
  **  (sll y l2 )
  **  (sll z l3 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) (l3_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_append_M (l1_2) (l2_2) (l3_2)) X ) ”
  &&  (sll x l1_2 )
  **  (sll y l2_2 )
  **  (sll z l3_2 ))
  **
  (ALL (retval: Z),
  (EX (l4: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l4)) X ) ”
  &&  (sll retval l4 ))
  -*
  ((sll retval ((@app Z) (((@app Z) (l1) (l2))) (l3)) )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_multi_append_entail_wit_1 : glibc_slist_clean_multi_append_entail_wit_1.
Axiom proof_of_glibc_slist_clean_multi_append_entail_wit_2 : glibc_slist_clean_multi_append_entail_wit_2.
Axiom proof_of_glibc_slist_clean_multi_append_return_wit_1 : glibc_slist_clean_multi_append_return_wit_1.
Axiom proof_of_glibc_slist_clean_multi_append_partial_solve_wit_1 : glibc_slist_clean_multi_append_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_multi_append_partial_solve_wit_2 : glibc_slist_clean_multi_append_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec : glibc_slist_clean_multi_append_low_level_spec_entail_high_level_spec.

End VC_Correct.
