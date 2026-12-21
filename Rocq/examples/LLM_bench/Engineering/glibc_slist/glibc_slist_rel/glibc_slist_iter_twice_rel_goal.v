From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_iter_twice_rel_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel Require Import glibc_slist_iter_twice_rel_c_program_spec.
Import glibc_slist_iter_twice_rel_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import glibc_slist_lib.
Require Import glibc_slist_iter_twice_rel_lib.
Local Open Scope sac_scope.

(*----- Function glibc_slist_clean_iter_twice -----*)

Definition glibc_slist_clean_iter_twice_safety_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH2 : (range l1 )),
  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_3 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + x_3 )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + x_3 )) ”
).

Definition glibc_slist_clean_iter_twice_safety_wit_3_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((s + x_3 ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_3_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> s)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((INT_MIN) <= (s + x_3 )) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_4 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH2 : (x_2 <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH4 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_5 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
).

Definition glibc_slist_clean_iter_twice_safety_wit_5_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ (((s + x_3 ) + x_4 ) <= INT_MAX) ”
.

Definition glibc_slist_clean_iter_twice_safety_wit_5_split_goal_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "sum" ) )) # Int  |-> (s + x_3 ))
  **  ((( &( "x" ) )) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  “ ((INT_MIN) <= ((s + x_3 ) + x_4 )) ”
.

Definition glibc_slist_clean_iter_twice_entail_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z)  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  (sll x l1 )
|--
  EX (l1_2: (@list Z))  (l2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x x l1_2 )
  **  (sll x l2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop ((@nil Z)) (l1) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  emp
).

Definition glibc_slist_clean_iter_twice_entail_wit_1_split_goal_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z))  (PreH1 : (range l1 )) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1)) X )),
  ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop ((@nil Z)) (l1) (0))) (glibc_slist_clean_iter_twice_M_loop_end)) X )
.

Definition glibc_slist_clean_iter_twice_entail_wit_2_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH2 : (y <> 0)) (PreH3 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH4 : (x_2 <> 0)) (PreH5 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH6 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) (((s + x_3 ) + x_4 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y_2 l1_3 )
  **  (sll y_2 l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z) (x_4: Z) (l0_2: (@list Z)) (y_2: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_4 <= INT_MAX)) (PreH3 : (x_3 >= INT_MIN)) (PreH4 : (x_4 >= INT_MIN)) (PreH5 : (l0 = ((@cons Z) (x_4) (l0_2)))) (PreH6 : (y <> 0)) (PreH7 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH8 : (x_2 <> 0)) (PreH9 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH10 : (range l1 )),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l0_2) (((s + x_3 ) + x_4 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y_2 l1_3 )
).

Definition glibc_slist_clean_iter_twice_entail_wit_2_2 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : (x_2 <> 0)) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH5 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z))  (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) (l2_2) ((s + x_3 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y l1_3 )
  **  (sll y l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (x_3 <= INT_MAX)) (PreH2 : (x_3 >= INT_MIN)) (PreH3 : (y = 0)) (PreH4 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH5 : (x_2 <> 0)) (PreH6 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH7 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_3) ((@nil Z)) ((s + x_3 )))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  (sllseg x y l1_3 )
).

Definition glibc_slist_clean_iter_twice_return_wit_1 :=
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (l2_2: (@list Z))  (r: Z) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (r)))) X ) ”
  &&  “ (s = r) ”
  &&  (sll x l2_2 )
) \/
(
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 = 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (l2_2: (@list Z)) ,
  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ ((@list Z) * Z)) (((@maketuple (@list Z) Z) (l2_2) (s)))) X ) ”
  &&  (sll x l2_2 )
).

Definition glibc_slist_clean_iter_twice_partial_solve_wit_1 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z)  (PreH1 : (x_2 <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH3 : (range l1 )),
  (sllseg x x_2 l1_2 )
  **  (sll x_2 l2 )
|--
  EX (x_3: Z)  (l0: (@list Z))  (y: Z) ,
  “ (l2 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (x_2 <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
.

Definition glibc_slist_clean_iter_twice_partial_solve_wit_2 :=
forall (X: (((@list Z) * Z) -> (unit -> Prop))) (l1: (@list Z)) (x: Z) (s: Z) (l1_2: (@list Z)) (l2: (@list Z)) (x_2: Z) (x_3: Z) (l0: (@list Z)) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (l2 = ((@cons Z) (x_3) (l0)))) (PreH3 : (x_2 <> 0)) (PreH4 : ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X )) (PreH5 : (range l1 )),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (sll y l0 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
|--
  EX (x_4: Z)  (l0_2: (@list Z))  (y_2: Z) ,
  “ (l0 = ((@cons Z) (x_4) (l0_2))) ”
  &&  “ (y <> 0) ”
  &&  “ (l2 = ((@cons Z) (x_3) (l0))) ”
  &&  “ (x_2 <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ ((@list Z) * Z) ((@list Z) * Z)) ((glibc_slist_clean_iter_twice_M_loop (l1_2) (l2) (s))) (glibc_slist_clean_iter_twice_M_loop_end)) X ) ”
  &&  “ (range l1 ) ”
  &&  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  (sll y_2 l0_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (sllseg x x_2 l1_2 )
.

Definition glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec :=
forall (l1: (@list Z)) (x: Z) ,
  (“ (range l1 ) ”
  &&  (sll x l1 ))
|--
EX (X: (((@list Z) * Z) -> (unit -> Prop))) (l1_2: (@list Z)) ,
  (“ (range l1_2 ) ”
  &&  “ ((@safeExec unit ((@list Z) * Z)) (@ATrue unit) (glibc_slist_clean_iter_twice_M (l1_2)) X ) ”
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

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_1 : glibc_slist_clean_iter_twice_safety_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_2 : glibc_slist_clean_iter_twice_safety_wit_2.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_3 : glibc_slist_clean_iter_twice_safety_wit_3.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_4 : glibc_slist_clean_iter_twice_safety_wit_4.
Axiom proof_of_glibc_slist_clean_iter_twice_safety_wit_5 : glibc_slist_clean_iter_twice_safety_wit_5.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_1 : glibc_slist_clean_iter_twice_entail_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_2_1 : glibc_slist_clean_iter_twice_entail_wit_2_1.
Axiom proof_of_glibc_slist_clean_iter_twice_entail_wit_2_2 : glibc_slist_clean_iter_twice_entail_wit_2_2.
Axiom proof_of_glibc_slist_clean_iter_twice_return_wit_1 : glibc_slist_clean_iter_twice_return_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_1 : glibc_slist_clean_iter_twice_partial_solve_wit_1.
Axiom proof_of_glibc_slist_clean_iter_twice_partial_solve_wit_2 : glibc_slist_clean_iter_twice_partial_solve_wit_2.
Axiom proof_of_glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec : glibc_slist_clean_iter_twice_low_level_spec_entail_high_level_spec.

End VC_Correct.
