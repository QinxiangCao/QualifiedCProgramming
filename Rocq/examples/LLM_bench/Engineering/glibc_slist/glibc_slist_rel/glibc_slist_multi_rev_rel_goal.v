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

Definition glibc_slist_clean_multi_rev_low_level_spec : Spec glibc_slist_clean_multi_rev_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (glibc_slist_clean_multi_rev_M (l1) (l2)) X ) ”
  &&  (sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition glibc_slist_clean_multi_rev_high_level_spec : Spec glibc_slist_clean_multi_rev_sig :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(x, y) =>
  ((sll x l1 )
  **  (sll y l2 )))
  (fun '(x, y) retval =>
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

Definition rev_append_local_low_level_spec : Spec rev_append_local_sig :=
  fun F =>
ALL (X: ((@list Z) -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(src, dst) =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) (rev_append_local_M (l1) (l2)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '(src, dst) retval =>
  (EX (l3: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (l3)) X ) ”
  &&  (sll retval l3 )))
  F.

Definition rev_append_local_low_level_spec_aux : Spec rev_append_local_sig :=
  fun F =>
ALL B : Type,
ALL (cont: ((@list Z) -> (@ MonadErr.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '(src, dst) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (@list Z) B) ((rev_append_local_M (l1) (l2))) (cont)) X ) ”
  &&  (sll src l1 )
  **  (sll dst l2 )))
  (fun '(src, dst) retval =>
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
