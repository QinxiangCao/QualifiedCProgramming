From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_app_rel_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_app_rel_c_program_spec.
Import glibc_slist_app_rel_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_app_rel_lib.
Local Open Scope sac_scope.

(*----- Function glibc_slist_clean_app -----*)

Definition glibc_slist_clean_app_entail_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_app_M (l1) (l2)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_app_M (l1) (l2)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_app_entail_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_app_M (l1) (l2)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X )
.

Definition glibc_slist_clean_app_return_wit_1 :=
(
forall (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X )),
  (sll retval l3 )
|--
  EX (l3_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3_2)) X ) ”
  &&  (sll retval l3_2 )
) \/
(
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_app_return_wit_1_split_goal_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l3: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) (((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X )),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X )
.

Definition glibc_slist_clean_app_partial_solve_wit_1 :=
forall (X: ((@list Z) -> (unit -> Prop))) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X )),
  (sll x l1 )
  **  (sll y l2 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X ) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) (@list Z)) ((list_append_raw_M (l1) (l2))) (residual_prog_in_glibc_slist_clean_app_M_call_1)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )
.

Definition glibc_slist_clean_app_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (l2: (@list Z)) (x: Z) (y: Z) ,
  ((sll x l1 )
  **  (sll y l2 ))
|--
EX (X: ((@list Z) -> (unit -> Prop))) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_app_M (l1_2) (l2_2)) X ) ”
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

Axiom proof_of_glibc_slist_clean_app_entail_wit_1 : glibc_slist_clean_app_entail_wit_1.
Axiom proof_of_glibc_slist_clean_app_return_wit_1 : glibc_slist_clean_app_return_wit_1.
Axiom proof_of_glibc_slist_clean_app_partial_solve_wit_1 : glibc_slist_clean_app_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_app_low_level_spec_entail_high_level_spec : glibc_slist_clean_app_low_level_spec_entail_high_level_spec.

End VC_Correct.
