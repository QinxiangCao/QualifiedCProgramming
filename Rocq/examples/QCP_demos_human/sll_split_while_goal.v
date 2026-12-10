From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_human.sll_merge_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_proof.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module split_while.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (X: (((@list Z) * (@list Z)) -> (unit -> Prop))),
HoareFun ([ * struct "list";  *  * struct "list";  *  * struct "list"], void)%ctype
  (fun '((_ as x), ((_ as p), (_ as q))) =>
  (EX (p_v: Z)  (q_v: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) ((@nil Z)) ((@nil Z))) X ) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v (@nil Z) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v (@nil Z) )))
  (fun '((_ as x), ((_ as p), (_ as q))) (_ : unit) =>
  (EX (s1: (@list Z))  (s2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 s1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 s2 )))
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
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (p_v_2: Z) (q_v_2: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (q_v = 0)) (PreH3 : (p_v = 0)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (sll x l )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_while_safety_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (q_v_2: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH3 : (x <> 0)) (PreH4 : (q_v = 0)) (PreH5 : (p_v = 0)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  ((( &( "x" ) )) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
  **  ((( &( "t" ) )) # Ptr  |-> x_next)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition split_while_entail_wit_1 :=
forall (l: (@list Z)) (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (x: Z) (p: Z) (q: Z) (p_v: Z) (q_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) ((@nil Z)) ((@nil Z))) X )),
  (sll x l )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v (@nil Z) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v (@nil Z) )
|--
  EX (l_2: (@list Z))  (l1: (@list Z))  (l2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1) (l2)) X ) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  (sll x l_2 )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
.

Definition split_while_entail_wit_2_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z) (l1_new_2: (@list Z)) (x_data_2: Z) (x_next_2: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l1_new_2) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data_2) (l2)))) X )) (PreH2 : (l1_new = ((@cons Z) (x_data_2) (l1_new_2)))) (PreH3 : (x_next <> 0)) (PreH4 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH5 : (x <> 0)) (PreH6 : (q_v = 0)) (PreH7 : (p_v = 0)),
  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  ((q) # Ptr  |-> x_next)
  **  (sll x_next ((@cons Z) (x_data_2) (l2)) )
  **  (sll x_next_2 l1_new_2 )
  **  ((( &( "t" ) )) # Ptr  |-> x_next_2)
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (p_v_2: Z)  (q_v_2: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X ) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  (sll x_next_2 l_2 )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1_2 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2_2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
.

Definition split_while_entail_wit_2_2 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (q_v_2: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x_next = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (x <> 0)) (PreH5 : (q_v = 0)) (PreH6 : (p_v = 0)),
  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  (sll x_next l1_new )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
  **  ((( &( "t" ) )) # Ptr  |-> x_next)
|--
  EX (l_2: (@list Z))  (l1_2: (@list Z))  (l2_2: (@list Z))  (p_v_2: Z)  (q_v_3: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_2) (l1_2) (l2_2)) X ) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  (sll x_next l_2 )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1_2 )
  **  ((q) # Ptr  |-> q_v_3)
  **  (sll q_v_3 l2_2 )
  **  ((( &( "t" ) )) # Ptr  |->_)
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x_next = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (x <> 0)) (PreH5 : (q_v = 0)) (PreH6 : (p_v = 0)),
  (sll x_next l1_new )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel ((@nil Z)) (((@cons Z) (x_data) (l1))) (l2)) X ) ”
  &&  emp
).

Definition split_while_entail_wit_2_2_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x_next = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (x <> 0)) (PreH5 : (q_v = 0)) (PreH6 : (p_v = 0)),
  (sll x_next l1_new )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel ((@nil Z)) (((@cons Z) (x_data) (l1))) (l2)) X ) ”
.

Definition split_while_entail_wit_2_2_split_goal_spatial :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x_next = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (x <> 0)) (PreH5 : (q_v = 0)) (PreH6 : (p_v = 0)),
  (sll x_next l1_new )
|--
  TT && emp 
.

Definition split_while_return_wit_1 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (p_v_2: Z) (q_v_2: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (q_v = 0)) (PreH4 : (p_v = 0)),
  (sll x l )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
|--
  EX (s1: (@list Z))  (s2: (@list Z))  (p_v_3: Z)  (q_v_3: Z) ,
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (s1) (s2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v_3)
  **  (sll p_v_3 s1 )
  **  ((q) # Ptr  |-> q_v_3)
  **  (sll q_v_3 s2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (q_v = 0)) (PreH4 : (p_v = 0)),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
  &&  emp
).

Definition split_while_return_wit_1_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (q_v = 0)) (PreH4 : (p_v = 0)),
  (sll x l )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z))) ((maketuple (l1) (l2)))) X ) ”
.

Definition split_while_return_wit_1_split_goal_spatial :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z)  (PreH1 : (x = 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (q_v = 0)) (PreH4 : (p_v = 0)),
  (sll x l )
|--
  TT && emp 
.

Definition split_while_partial_solve_wit_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (p_v_2: Z) (q_v_2: Z)  (PreH1 : (x <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH3 : (q_v = 0)) (PreH4 : (p_v = 0)),
  (sll x l )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
|--
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  (sll x l )
  **  ((p) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
.

Definition split_while_partial_solve_wit_2 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (p_v_2: Z) (q_v_2: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH2 : (x <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH4 : (q_v = 0)) (PreH5 : (p_v = 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> p_v_2)
  **  (sll x_next l1_new )
  **  ((p) # Ptr  |-> x)
  **  (sll p_v_2 l1 )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (((@cons Z) (x_data) (l1_new))) (l1) (l2)) X ) ”
  &&  “ (((@cons Z) (x_data) (l1_new)) = ((@cons Z) (x_data) (l1_new))) ”
  &&  “ (x <> 0) ”
  &&  “ (l = ((@cons Z) (x_data) (l1_new))) ”
  &&  “ (x <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X ) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  ((p) # Ptr  |-> x)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> p_v_2)
  **  (sll p_v_2 l1 )
  **  (sll x_next l1_new )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
.

Definition split_while_partial_solve_wit_3 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (q_v_2: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z)  (PreH1 : (x_next <> 0)) (PreH2 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH3 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH4 : (x <> 0)) (PreH5 : (q_v = 0)) (PreH6 : (p_v = 0)),
  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
  **  (sll x_next l1_new )
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
|--
  EX (y: Z) ,
  “ (x_next <> 0) ”
  &&  “ (x_next <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l1_new))) ”
  &&  “ (x <> 0) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  (sll x_next l1_new )
  **  (sll y l1 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
.

Definition split_while_partial_solve_wit_4 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (p: Z) (q: Z) (p_v: Z) (q_v: Z) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (x: Z) (q_v_2: Z) (l1_new: (@list Z)) (x_data: Z) (x_next: Z) (y: Z) (l1_new_2: (@list Z)) (x_data_2: Z) (x_next_2: Z)  (PreH1 : (l1_new = ((@cons Z) (x_data_2) (l1_new_2)))) (PreH2 : (x_next <> 0)) (PreH3 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH4 : (l = ((@cons Z) (x_data) (l1_new)))) (PreH5 : (x <> 0)) (PreH6 : (q_v = 0)) (PreH7 : (p_v = 0)),
  ((&((x_next)  # "list" ->ₛ "data")) # Int  |-> x_data_2)
  **  ((&((x_next)  # "list" ->ₛ "next")) # Ptr  |-> q_v_2)
  **  (sll x_next_2 l1_new_2 )
  **  (sll y l1 )
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((p) # Ptr  |-> x)
  **  ((q) # Ptr  |-> x_next)
  **  (sll q_v_2 l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (((@cons Z) (x_data_2) (l1_new_2))) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (((@cons Z) (x_data_2) (l1_new_2)) = ((@cons Z) (x_data_2) (l1_new_2))) ”
  &&  “ (x_next <> 0) ”
  &&  “ (l1_new = ((@cons Z) (x_data_2) (l1_new_2))) ”
  &&  “ (x_next <> 0) ”
  &&  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l1_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  “ (l = ((@cons Z) (x_data) (l1_new))) ”
  &&  “ (x <> 0) ”
  &&  “ (q_v = 0) ”
  &&  “ (p_v = 0) ”
  &&  ((q) # Ptr  |-> x_next)
  **  ((&((x_next)  # "list" ->ₛ "data")) # Int  |-> x_data_2)
  **  ((&((x_next)  # "list" ->ₛ "next")) # Ptr  |-> q_v_2)
  **  (sll q_v_2 l2 )
  **  (sll x_next_2 l1_new_2 )
  **  ((p) # Ptr  |-> x)
  **  (sll x ((@cons Z) (x_data) (l1)) )
.

Definition split_while_which_implies_wit_1 :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
|--
  EX (l1_new: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (l1 = ((@cons Z) (x_data) (l1_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
.

Definition split_while_which_implies_wit_2 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p: Z) (p_v: Z) (x: Z) (q: Z) (q_v: Z) (p_v_next: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  ((p) # Ptr  |-> p_v)
  **  ((&((p_v)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((p_v)  # "list" ->ₛ "next")) # Ptr  |-> p_v_next)
  **  (sll p_v_next l1 )
  **  (sll x l_new )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x_data) (l1)) )
  **  (sll x l_new )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v l2 )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X ) ”
  &&  emp
).

Definition split_while_which_implies_wit_2_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (p_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l) (l1) (l2)) X )) (PreH2 : (l = ((@cons Z) (x_data) (l_new)))) (PreH3 : (p_v <> 0)),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l_new) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )
.

Definition split_while_which_implies_wit_3 :=
forall (l1: (@list Z)) (x: Z)  (PreH1 : (x <> 0)),
  (sll x l1 )
|--
  EX (l1_new: (@list Z))  (x_data: Z)  (x_next: Z) ,
  “ (l1 = ((@cons Z) (x_data) (l1_new))) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_data)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> x_next)
  **  (sll x_next l1_new )
.

Definition split_while_which_implies_wit_4 :=
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (x_data2: Z) (q: Z) (q_v: Z) (x: Z) (p: Z) (p_v: Z) (q_v_next: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data2) (l_new)))) (PreH3 : (q_v <> 0)),
  ((q) # Ptr  |-> q_v)
  **  ((&((q_v)  # "list" ->ₛ "data")) # Int  |-> x_data2)
  **  ((&((q_v)  # "list" ->ₛ "next")) # Ptr  |-> q_v_next)
  **  (sll q_v_next l2 )
  **  (sll x l_new )
  **  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x_data) (l1)) )
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X ) ”
  &&  ((p) # Ptr  |-> p_v)
  **  (sll p_v ((@cons Z) (x_data) (l1)) )
  **  ((q) # Ptr  |-> q_v)
  **  (sll q_v ((@cons Z) (x_data2) (l2)) )
  **  (sll x l_new )
) \/
(
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (x_data2: Z) (q_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data2) (l_new)))) (PreH3 : (q_v <> 0)),
  TT && emp 
|--
  “ ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X ) ”
  &&  emp
).

Definition split_while_which_implies_wit_4_split_goal_1 :=
forall (X: (((@list Z) * (@list Z)) -> (unit -> Prop))) (l: (@list Z)) (l1: (@list Z)) (l2: (@list Z)) (l_new: (@list Z)) (x_data: Z) (x_data2: Z) (q_v: Z)  (PreH1 : ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ ((@list Z) * (@list Z)) ((@list Z) * (@list Z))) ((split_rec_rel (l) (l2) (((@cons Z) (x_data) (l1))))) (reversepair)) X )) (PreH2 : (l = ((@cons Z) (x_data2) (l_new)))) (PreH3 : (q_v <> 0)),
  ((@safeExec unit ((@list Z) * (@list Z))) (@ATrue unit) (split_rec_rel (l_new) (((@cons Z) (x_data) (l1))) (((@cons Z) (x_data2) (l2)))) X )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.
Include safeexec_Strategy_Correct.

Axiom proof_of_split_while_safety_wit_1 : split_while_safety_wit_1.
Axiom proof_of_split_while_safety_wit_2 : split_while_safety_wit_2.
Axiom proof_of_split_while_entail_wit_1 : split_while_entail_wit_1.
Axiom proof_of_split_while_entail_wit_2_1 : split_while_entail_wit_2_1.
Axiom proof_of_split_while_entail_wit_2_2 : split_while_entail_wit_2_2.
Axiom proof_of_split_while_return_wit_1 : split_while_return_wit_1.
Axiom proof_of_split_while_partial_solve_wit_1 : split_while_partial_solve_wit_1.
Axiom proof_of_split_while_partial_solve_wit_2 : split_while_partial_solve_wit_2.
Axiom proof_of_split_while_partial_solve_wit_3 : split_while_partial_solve_wit_3.
Axiom proof_of_split_while_partial_solve_wit_4 : split_while_partial_solve_wit_4.
Axiom proof_of_split_while_which_implies_wit_1 : split_while_which_implies_wit_1.
Axiom proof_of_split_while_which_implies_wit_2 : split_while_which_implies_wit_2.
Axiom proof_of_split_while_which_implies_wit_3 : split_while_which_implies_wit_3.
Axiom proof_of_split_while_which_implies_wit_4 : split_while_which_implies_wit_4.

End VC_Correct.
