From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module split_while.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
ALL (pv: Z),
ALL (qv: Z),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (“ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) ((@nil Z)) ((@nil Z))) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )))
  F.
End split_while.
End Specs.

Module FnPtrSpec.
Module split_while.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "split_while" ) ) Specs.split_while.low_level_spec.
End split_while.
End FnPtrSpec.

(*----- Function split_while -----*)

Definition split_while_safety_wit_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (pv: Z) (qv: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_while_safety_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (p_next: Z) (qv: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_head <> 0)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> qv)
  **  ((&((p_head)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((p_head)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l1 )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l_new )
  **  (sll qv l2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_while_entail_wit_1 :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (pv: Z) (qv: Z) (x: Z) (p: Z) (q: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) ((@nil Z)) ((@nil Z))) X )),
  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv (@nil Z) )
  **  (sll qv (@nil Z) )
|--
  EX (l_2: (@list Z))  (l1: (@list Z))  (l2: (@list Z))  (pv_2: Z)  (qv_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1) (l2)) X ) ”
  &&  ((p) # Ptr  |-> pv_2)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll x l_2 )
  **  (sll pv_2 l1 )
  **  (sll qv_2 l2 )
.

Definition split_while_entail_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (pv: Z) (qv: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (l1_new: (@list Z))  (x_data: Z)  (x_next: Z)  (pv_2: Z)  (qv_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (l_2 = ((@cons Z) (x_data) (l1_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  ((p) # Ptr  |-> pv_2)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll x_next l1_new )
  **  (sll pv_2 l1_2 )
  **  (sll qv_2 l2_2 )
.

Definition split_while_entail_wit_3 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x_next: Z) (pv: Z) (qv: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> pv)
  **  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> qv)
  **  (sll x_next l1_new )
  **  (sll pv l1 )
  **  (sll qv l2 )
  **  ((( &( "t" ) )) # Ptr  |-> x_next)
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (l_new: (@list Z))  (x_data_2: Z)  (p_head: Z)  (p_next: Z)  (qv_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2_2) (((@cons Z) (x_data_2) (l1_2))))) (reversepair)) X ) ”
  &&  “ (l_2 = ((@cons Z) (x_data_2) (l_new))) ”
  &&  “ (p_head <> 0) ”
  &&  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> qv_2)
  **  ((&((p_head)  # "list" ->ₛ "data")) # Int  |-> x_data_2)
  **  ((&((p_head)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l1_2 )
  **  (sll x_next l_new )
  **  (sll qv_2 l2_2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  emp
).

Definition split_while_entail_wit_3_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )
.

Definition split_while_entail_wit_4 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (p_next: Z) (qv: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))) (PreH4 : (p_head <> 0)),
  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> qv)
  **  ((&((p_head)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((p_head)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l1 )
  **  (sll x l_new )
  **  (sll qv l2 )
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (l1_new: (@list Z))  (x_data_2: Z)  (x_data2: Z)  (x_next: Z)  (p_head_2: Z)  (qv_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_2) (l2_2) (((@cons Z) (x_data_2) (l1_2))))) (reversepair)) X ) ”
  &&  “ (x <> 0) ”
  &&  “ (l_2 = ((@cons Z) (x_data2) (l1_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data2)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  ((p) # Ptr  |-> p_head_2)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll p_head_2 ((@cons Z) (x_data_2) (l1_2)) )
  **  (sll qv_2 l2_2 )
  **  (sll x_next l1_new )
.

Definition split_while_entail_wit_5 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x_data2: Z) (x_next: Z) (p_head: Z) (qv: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data2) (l1_new)))),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data2)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> qv)
  **  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> x)
  **  (sll p_head ((@cons Z) (x_data) (l1)) )
  **  (sll qv l2 )
  **  (sll x_next l1_new )
  **  ((( &( "t" ) )) # Ptr  |-> x_next)
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (l_new: (@list Z))  (x_data_2: Z)  (x_data2_2: Z)  (p_head_2: Z)  (q_head: Z)  (q_next: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_new) (((@cons Z) (x_data_2) (l1_2))) (((@cons Z) (x_data2_2) (l2_2)))) X ) ”
  &&  “ (l_2 = ((@cons Z) (x_data2_2) (l_new))) ”
  &&  “ (q_head <> 0) ”
  &&  ((p) # Ptr  |-> p_head_2)
  **  ((q) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x_data2_2)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_next)
  **  (sll q_next l2_2 )
  **  (sll p_head_2 ((@cons Z) (x_data_2) (l1_2)) )
  **  (sll x_next l_new )
  **  ((( &( "t" ) )) # Ptr  |->_)
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x_data2: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data2) (l1_new)))),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l1_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X ) ”
  &&  emp
).

Definition split_while_entail_wit_5_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l1_new: (@list Z)) (x_data: Z) (x_data2: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (x <> 0)) (PreH3 : (l = ((@cons Z) (x_data2) (l1_new)))),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l1_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X )
.

Definition split_while_entail_wit_6_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (x_data2: Z) (p_head: Z) (q_head: Z) (q_next: Z) (x: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X )) (PreH2 : (l = ((@cons Z) (x_data2) (l_new)))) (PreH3 : (q_head <> 0)),
  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> q_head)
  **  ((&((q_head)  # "list" ->ₛ "data")) # Int  |-> x_data2)
  **  ((&((q_head)  # "list" ->ₛ "next")) # Ptr  |-> q_next)
  **  (sll q_next l2 )
  **  (sll p_head ((@cons Z) (x_data) (l1)) )
  **  (sll x l_new )
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (pv: Z)  (qv: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l_2 )
  **  (sll pv l1_2 )
  **  (sll qv l2_2 )
.

Definition split_while_entail_wit_6_2 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (p_next: Z) (qv: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))) (PreH4 : (p_head <> 0)),
  ((p) # Ptr  |-> p_head)
  **  ((q) # Ptr  |-> qv)
  **  ((&((p_head)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((p_head)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (sll p_next l1 )
  **  (sll x l_new )
  **  (sll qv l2 )
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (pv: Z)  (qv_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X ) ”
  &&  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv_2)
  **  (sll x l_2 )
  **  (sll pv l1_2 )
  **  (sll qv_2 l2_2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))) (PreH4 : (p_head <> 0)),
  (sll x l_new )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel ((@nil Z)) (((@cons Z) (x_data) (l1))) (l2)) X ) ”
  &&  emp
).

Definition split_while_entail_wit_6_2_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))) (PreH4 : (p_head <> 0)),
  (sll x l_new )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel ((@nil Z)) (((@cons Z) (x_data) (l1))) (l2)) X ) ”
.

Definition split_while_entail_wit_6_2_split_goal_spatial :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_head: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l_new)))) (PreH4 : (p_head <> 0)),
  (sll x l_new )
|--
  TT && emp 
.

Definition split_while_return_wit_1 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (pv: Z) (qv: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  ((p) # Ptr  |-> pv)
  **  ((q) # Ptr  |-> qv)
  **  (sll x l )
  **  (sll pv l1 )
  **  (sll qv l2 )
|--
  EX (s1: (@list Z))  (s2: (@list Z))  (pv': Z)  (qv': Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> pv')
  **  ((q) # Ptr  |-> qv')
  **  (sll pv' s1 )
  **  (sll qv' s2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
  &&  emp
).

Definition split_while_return_wit_1_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
.

Definition split_while_return_wit_1_split_goal_spatial :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )),
  (sll x l )
|--
  TT && emp 
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_split_while_safety_wit_1 : split_while_safety_wit_1.
Axiom proof_of_split_while_safety_wit_2 : split_while_safety_wit_2.
Axiom proof_of_split_while_entail_wit_1 : split_while_entail_wit_1.
Axiom proof_of_split_while_entail_wit_2 : split_while_entail_wit_2.
Axiom proof_of_split_while_entail_wit_3 : split_while_entail_wit_3.
Axiom proof_of_split_while_entail_wit_4 : split_while_entail_wit_4.
Axiom proof_of_split_while_entail_wit_5 : split_while_entail_wit_5.
Axiom proof_of_split_while_entail_wit_6_1 : split_while_entail_wit_6_1.
Axiom proof_of_split_while_entail_wit_6_2 : split_while_entail_wit_6_2.
Axiom proof_of_split_while_return_wit_1 : split_while_return_wit_1.

End VC_Correct.
