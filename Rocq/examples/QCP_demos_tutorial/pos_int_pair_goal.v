From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_strategy_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_strategy_proof.

Module Specs.
Module swap2.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p y x )))
  F.
End swap2.
Module swap.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p y x )))
  F.
End swap.
Module slow_sub.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  (“ (x >= y) ”
  &&  (store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p (x - y ) 0 )))
  F.
End slow_sub.
Module getx.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], i32)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p retval =>
  (“ (retval >= 0) ”
  &&  (store_pos_int_pair p x y )))
  F.
End getx.
Module diffx2.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
ALL (qx: Z),
ALL (qy: Z),
HoareFun ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  F.
End diffx2.
Module diffx1.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
ALL (qx: Z),
ALL (qy: Z),
HoareFun ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  F.
End diffx1.
End Specs.

Module FnPtrSpec.
Module swap2.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap2" ) ) Specs.swap2.default.
End swap2.
Module swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.default.
End swap.
Module slow_sub.
Definition default : Assertion :=
  func_ptr_spec ( &( "slow_sub" ) ) Specs.slow_sub.default.
End slow_sub.
Module getx.
Definition default : Assertion :=
  func_ptr_spec ( &( "getx" ) ) Specs.getx.default.
End getx.
Module diffx2.
Definition default : Assertion :=
  func_ptr_spec ( &( "diffx2" ) ) Specs.diffx2.default.
End diffx2.
Module diffx1.
Definition default : Assertion :=
  func_ptr_spec ( &( "diffx1" ) ) Specs.diffx1.default.
End diffx1.
End FnPtrSpec.

(*----- Function diffx1 -----*)

Definition diffx1_safety_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= 0)) (PreH6 : (py >= 0)) (PreH7 : (qx >= 0)) (PreH8 : (px >= 0)),
  (store_pos_int_pair q qx qy )
  **  (store_pos_int_pair p px py )
  **  ((( &( "temp" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((px - qx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (px - qx )) ”
.

Definition diffx1_entail_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (qy <= INT_MAX) ”
  &&  “ (py <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qy >= 0) ”
  &&  “ (py >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px >= 0) ”
  &&  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx1_return_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= 0)) (PreH6 : (py >= 0)) (PreH7 : (qx >= 0)) (PreH8 : (px >= 0)),
  (store_pos_int_pair q qx qy )
  **  (store_pos_int_pair p px py )
|--
  “ ((px - qx ) = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx1_partial_solve_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= 0)) (PreH6 : (py >= 0)) (PreH7 : (qx >= 0)) (PreH8 : (px >= 0)),
  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (qy <= INT_MAX) ”
  &&  “ (py <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qy >= 0) ”
  &&  “ (py >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> px)
  **  (store_pos_int_pair_y_only p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx1_partial_solve_wit_2 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (qy <= INT_MAX)) (PreH2 : (py <= INT_MAX)) (PreH3 : (qx <= INT_MAX)) (PreH4 : (px <= INT_MAX)) (PreH5 : (qy >= 0)) (PreH6 : (py >= 0)) (PreH7 : (qx >= 0)) (PreH8 : (px >= 0)),
  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (qy <= INT_MAX) ”
  &&  “ (py <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qy >= 0) ”
  &&  “ (py >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px >= 0) ”
  &&  ((&((q)  # "int_pair" ->ₛ "a")) # Int  |-> qx)
  **  (store_pos_int_pair_y_only q qx qy )
  **  (store_pos_int_pair p px py )
.

(*----- Function diffx2 -----*)

Definition diffx2_safety_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (px >= 0)) (PreH2 : (qx >= 0)) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)),
  (store_pos_int_pair q qx qy )
  **  (store_pos_int_pair p px py )
  **  ((( &( "temp" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ ((px - qx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (px - qx )) ”
.

Definition diffx2_entail_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (px >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx2_return_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (px >= 0)) (PreH2 : (qx >= 0)) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)),
  (store_pos_int_pair q qx qy )
  **  (store_pos_int_pair p px py )
|--
  “ ((px - qx ) = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx2_partial_solve_wit_1 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (px >= 0)) (PreH2 : (qx >= 0)) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)),
  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (px >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> px)
  **  (store_pos_int_pair_y_only p px py )
  **  (store_pos_int_pair q qx qy )
.

Definition diffx2_partial_solve_wit_2 :=
forall (px: Z) (py: Z) (qx: Z) (qy: Z) (p: Z) (q: Z)  (PreH1 : (px >= 0)) (PreH2 : (qx >= 0)) (PreH3 : (px <= INT_MAX)) (PreH4 : (qx <= INT_MAX)),
  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )
|--
  “ (px >= 0) ”
  &&  “ (qx >= 0) ”
  &&  “ (px <= INT_MAX) ”
  &&  “ (qx <= INT_MAX) ”
  &&  ((&((q)  # "int_pair" ->ₛ "a")) # Int  |-> qx)
  **  (store_pos_int_pair_y_only q qx qy )
  **  (store_pos_int_pair p px py )
.

(*----- Function getx -----*)

Definition getx_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_pos_int_pair p x y )
|--
  “ (x >= 0) ”
  &&  (store_pos_int_pair p x y )
.

Definition getx_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_pos_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  (store_pos_int_pair_y_only p x y )
.

(*----- Function slow_sub -----*)

Definition slow_sub_safety_wit_1 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (x >= y)) (PreH2 : (x0 >= 0)) (PreH3 : (y0 >= 0)) (PreH4 : ((x - x0 ) = (y - y0 ))) (PreH5 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition slow_sub_safety_wit_2 :=
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((x0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x0 - 1 )) ”
) \/
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((x0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x0 - 1 )) ”
).

Definition slow_sub_safety_wit_2_split_goal_1 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((x0 - 1 ) <= INT_MAX) ”
.

Definition slow_sub_safety_wit_2_split_goal_2 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((INT_MIN) <= (x0 - 1 )) ”
.

Definition slow_sub_safety_wit_3 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition slow_sub_safety_wit_4 :=
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((y0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y0 - 1 )) ”
) \/
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((y0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y0 - 1 )) ”
).

Definition slow_sub_safety_wit_4_split_goal_1 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((y0 - 1 ) <= INT_MAX) ”
.

Definition slow_sub_safety_wit_4_split_goal_2 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((INT_MIN) <= (y0 - 1 )) ”
.

Definition slow_sub_safety_wit_5 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition slow_sub_entail_wit_1 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= y)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x y )
|--
  EX (x0: Z)  (y0: Z) ,
  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x0 y0 )
.

Definition slow_sub_entail_wit_2 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) (y0 - 1 ) )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  EX (x0_2: Z)  (y0_2: Z) ,
  “ (x >= y) ”
  &&  “ (x0_2 >= 0) ”
  &&  “ (y0_2 >= 0) ”
  &&  “ ((x - x0_2 ) = (y - y0_2 )) ”
  &&  “ (x >= x0_2) ”
  &&  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x0_2 y0_2 )
.

Definition slow_sub_return_wit_1 :=
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 = 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  (store_pos_int_pair p (x - y ) 0 )
) \/
(
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 = 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  (store_pos_int_pair p (x - y ) 0 )
).

Definition slow_sub_return_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 = 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  (store_pos_int_pair p (x - y ) 0 )
.

Definition slow_sub_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (x >= y)) (PreH2 : (x0 >= 0)) (PreH3 : (y0 >= 0)) (PreH4 : ((x - x0 ) = (y - y0 ))) (PreH5 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y0)
  **  (store_pos_int_pair_x_only p x0 y0 )
.

Definition slow_sub_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  “ (y0 <> 0) ”
  &&  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x0)
  **  (store_pos_int_pair_y_only p x0 y0 )
.

Definition slow_sub_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p x0 y0 )
|--
  “ (y0 <> 0) ”
  &&  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |->_)
  **  (store_pos_int_pair_y_only p x0 y0 )
.

Definition slow_sub_partial_solve_wit_4 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
|--
  “ (y0 <> 0) ”
  &&  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y0)
  **  (store_pos_int_pair_x_only p (x0 - 1 ) y0 )
.

Definition slow_sub_partial_solve_wit_5 :=
forall (x: Z) (y: Z) (p: Z) (x0: Z) (y0: Z)  (PreH1 : (y0 <> 0)) (PreH2 : (x >= y)) (PreH3 : (x0 >= 0)) (PreH4 : (y0 >= 0)) (PreH5 : ((x - x0 ) = (y - y0 ))) (PreH6 : (x >= x0)),
  (store_pos_int_pair p (x0 - 1 ) y0 )
|--
  “ (y0 <> 0) ”
  &&  “ (x >= y) ”
  &&  “ (x0 >= 0) ”
  &&  “ (y0 >= 0) ”
  &&  “ ((x - x0 ) = (y - y0 )) ”
  &&  “ (x >= x0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |->_)
  **  (store_pos_int_pair_x_only p (x0 - 1 ) y0 )
.

(*----- Function swap -----*)

Definition swap_entail_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x y )
|--
  “ (y >= 0) ”
  &&  “ (x >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
.

Definition swap_entail_wit_2 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (y >= 0)) (PreH2 : (x >= 0)),
  ((( &( "temp" ) )) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (y >= 0) ”
  &&  “ (x >= 0) ”
  &&  (store_pos_int_pair p y x )
  **  ((( &( "temp" ) )) # Int  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
.

Definition swap_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (y >= 0)) (PreH2 : (x >= 0)),
  (store_pos_int_pair p y x )
|--
  (store_pos_int_pair p y x )
.

(*----- Function swap2 -----*)

Definition swap2_entail_wit_1 :=
forall (x: Z) (y: Z) (p: Z) ,
  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x y )
|--
  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_pos_int_pair p x y )
.

Definition swap2_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)),
  (store_pos_int_pair p y x )
|--
  (store_pos_int_pair p y x )
.

Definition swap2_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)),
  (store_pos_int_pair p x y )
|--
  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  (store_pos_int_pair_y_only p x y )
.

Definition swap2_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)),
  (store_pos_int_pair p x y )
|--
  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
  **  (store_pos_int_pair_x_only p x y )
.

Definition swap2_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)),
  (store_pos_int_pair p x y )
|--
  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |->_)
  **  (store_pos_int_pair_y_only p x y )
.

Definition swap2_partial_solve_wit_4 :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)),
  (store_pos_int_pair p y y )
|--
  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |->_)
  **  (store_pos_int_pair_x_only p y y )
.

Module Type VC_Correct.

Include pos_int_pair_Strategy_Correct.

Axiom proof_of_diffx1_safety_wit_1 : diffx1_safety_wit_1.
Axiom proof_of_diffx1_entail_wit_1 : diffx1_entail_wit_1.
Axiom proof_of_diffx1_return_wit_1 : diffx1_return_wit_1.
Axiom proof_of_diffx1_partial_solve_wit_1 : diffx1_partial_solve_wit_1.
Axiom proof_of_diffx1_partial_solve_wit_2 : diffx1_partial_solve_wit_2.
Axiom proof_of_diffx2_safety_wit_1 : diffx2_safety_wit_1.
Axiom proof_of_diffx2_entail_wit_1 : diffx2_entail_wit_1.
Axiom proof_of_diffx2_return_wit_1 : diffx2_return_wit_1.
Axiom proof_of_diffx2_partial_solve_wit_1 : diffx2_partial_solve_wit_1.
Axiom proof_of_diffx2_partial_solve_wit_2 : diffx2_partial_solve_wit_2.
Axiom proof_of_getx_return_wit_1 : getx_return_wit_1.
Axiom proof_of_getx_partial_solve_wit_1 : getx_partial_solve_wit_1.
Axiom proof_of_slow_sub_safety_wit_1 : slow_sub_safety_wit_1.
Axiom proof_of_slow_sub_safety_wit_2 : slow_sub_safety_wit_2.
Axiom proof_of_slow_sub_safety_wit_3 : slow_sub_safety_wit_3.
Axiom proof_of_slow_sub_safety_wit_4 : slow_sub_safety_wit_4.
Axiom proof_of_slow_sub_safety_wit_5 : slow_sub_safety_wit_5.
Axiom proof_of_slow_sub_entail_wit_1 : slow_sub_entail_wit_1.
Axiom proof_of_slow_sub_entail_wit_2 : slow_sub_entail_wit_2.
Axiom proof_of_slow_sub_return_wit_1 : slow_sub_return_wit_1.
Axiom proof_of_slow_sub_partial_solve_wit_1 : slow_sub_partial_solve_wit_1.
Axiom proof_of_slow_sub_partial_solve_wit_2 : slow_sub_partial_solve_wit_2.
Axiom proof_of_slow_sub_partial_solve_wit_3 : slow_sub_partial_solve_wit_3.
Axiom proof_of_slow_sub_partial_solve_wit_4 : slow_sub_partial_solve_wit_4.
Axiom proof_of_slow_sub_partial_solve_wit_5 : slow_sub_partial_solve_wit_5.
Axiom proof_of_swap_entail_wit_1 : swap_entail_wit_1.
Axiom proof_of_swap_entail_wit_2 : swap_entail_wit_2.
Axiom proof_of_swap_return_wit_1 : swap_return_wit_1.
Axiom proof_of_swap2_entail_wit_1 : swap2_entail_wit_1.
Axiom proof_of_swap2_return_wit_1 : swap2_return_wit_1.
Axiom proof_of_swap2_partial_solve_wit_1 : swap2_partial_solve_wit_1.
Axiom proof_of_swap2_partial_solve_wit_2 : swap2_partial_solve_wit_2.
Axiom proof_of_swap2_partial_solve_wit_3 : swap2_partial_solve_wit_3.
Axiom proof_of_swap2_partial_solve_wit_4 : swap2_partial_solve_wit_4.

End VC_Correct.
