From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module exgcd.
Definition Proof : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
(orp
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v))
(orp
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))
  (EX (x_v_3: Z)  (y_v_3: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_3 ) + (b * y_v_3 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_3)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_3)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_3)
  **  ((y) # Int  |-> y_v_3)))))
  F.
Definition Inter : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.
End exgcd.
Module abs.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End abs.
End Specs.

Module FnPtrSpec.
Module exgcd.
Definition Proof : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.Proof.
Definition Inter : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.Inter.
End exgcd.
Module abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.default.
End abs.
End FnPtrSpec.

(*----- Function exgcd -----*)

Definition exgcd_safety_wit_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b = 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_3 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a < 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition exgcd_safety_wit_4 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a < 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition exgcd_safety_wit_5 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a >= 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_6 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a = 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_7 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a <> 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition exgcd_safety_wit_8 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a < 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> (-1))
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_9 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a = 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> 0)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_10 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a <> 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |-> 1)
  **  ((y) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition exgcd_safety_wit_11 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ ((a <> (INT_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition exgcd_safety_wit_12 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
.

Definition exgcd_safety_wit_13 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
.

Definition exgcd_safety_wit_14 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((a <> (INT_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition exgcd_safety_wit_15 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
) \/
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
).

Definition exgcd_safety_wit_15_split_goal_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
.

Definition exgcd_safety_wit_15_split_goal_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
.

Definition exgcd_safety_wit_16 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
) \/
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
).

Definition exgcd_safety_wit_16_split_goal_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
.

Definition exgcd_safety_wit_16_split_goal_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
.

Definition exgcd_safety_wit_17 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((a <> (INT_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition exgcd_safety_wit_18 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
) \/
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
).

Definition exgcd_safety_wit_18_split_goal_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((x_v - ((a ÷ b ) * y_v ) ) <= INT_MAX) ”
.

Definition exgcd_safety_wit_18_split_goal_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((INT_MIN) <= (x_v - ((a ÷ b ) * y_v ) )) ”
.

Definition exgcd_safety_wit_19 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
) \/
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
).

Definition exgcd_safety_wit_19_split_goal_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (((a ÷ b ) * y_v ) <= INT_MAX) ”
.

Definition exgcd_safety_wit_19_split_goal_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((INT_MIN) <= ((a ÷ b ) * y_v )) ”
.

Definition exgcd_safety_wit_20 :=
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> x_v)
  **  ((x) # Int  |-> y_v)
  **  ((( &( "g" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ ((a <> (INT_MIN)) \/ (b <> (-1))) ”
  &&  “ (b <> 0) ”
.

Definition exgcd_return_wit_1 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  ((y) # Int  |-> (x_v - ((a ÷ b ) * y_v ) ))
  **  ((x) # Int  |-> y_v)
|--
  EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2)
) \/
(
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs ((x_v - ((a ÷ b ) * 0 ) ))) <= 1) ”
  &&  “ (((a * 0 ) + (b * (x_v - ((a ÷ b ) * 0 ) ) ) ) = (Zgcd (a) (b))) ”
  &&  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
).

Definition exgcd_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  ((Zabs ((x_v - ((a ÷ b ) * 0 ) ))) <= 1)
.

Definition exgcd_return_wit_1_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  (((a * 0 ) + (b * (x_v - ((a ÷ b ) * 0 ) ) ) ) = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_1_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) = 0)) (PreH4 : ((Zabs (x_v)) <= 1)) (PreH5 : (y_v = 0)) (PreH6 : (b <> 0)) (PreH7 : (INT_MIN < a)) (PreH8 : (a <= INT_MAX)) (PreH9 : (INT_MIN < b)) (PreH10 : (b <= INT_MAX)),
  (retval = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_2 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> (x_v - ((a ÷ b ) * y_v ) ))
  **  ((x) # Int  |-> y_v)
|--
  EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_2)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_2)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2)
) \/
(
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs ((0 - ((a ÷ b ) * y_v ) ))) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ (((a * y_v ) + (b * (0 - ((a ÷ b ) * y_v ) ) ) ) = (Zgcd (a) (b))) ”
  &&  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
).

Definition exgcd_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((Zabs ((0 - ((a ÷ b ) * y_v ) ))) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) ))
.

Definition exgcd_return_wit_2_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) ))
.

Definition exgcd_return_wit_2_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  (((a * y_v ) + (b * (0 - ((a ÷ b ) * y_v ) ) ) ) = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_2_split_goal_4 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) = 0)) (PreH5 : (x_v = 0)) (PreH6 : ((Zabs (y_v)) <= 1)) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  (retval = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_3 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((y) # Int  |-> (x_v - ((a ÷ b ) * y_v ) ))
  **  ((x) # Int  |-> y_v)
|--
  EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_2)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_2)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2)
) \/
(
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs ((x_v - ((a ÷ b ) * y_v ) ))) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ (((a * y_v ) + (b * (x_v - ((a ÷ b ) * y_v ) ) ) ) = (Zgcd (a) (b))) ”
  &&  “ (retval = (Zgcd (a) (b))) ”
  &&  emp
).

Definition exgcd_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((Zabs ((x_v - ((a ÷ b ) * y_v ) ))) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) ))
.

Definition exgcd_return_wit_3_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) ))
.

Definition exgcd_return_wit_3_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  (((a * y_v ) + (b * (x_v - ((a ÷ b ) * y_v ) ) ) ) = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_3_split_goal_4 :=
forall (a: Z) (b: Z) (retval: Z) (x_v: Z) (y_v: Z)  (PreH1 : (retval = (Zgcd (b) ((a % ( b ) ))))) (PreH2 : (((b * x_v ) + ((a % ( b ) ) * y_v ) ) = (Zgcd (b) ((a % ( b ) ))))) (PreH3 : ((a % ( b ) ) <> 0)) (PreH4 : ((b % ( (a % ( b ) ) ) ) <> 0)) (PreH5 : ((Zabs (x_v)) <= ((Zabs ((a % ( b ) ))) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH6 : ((Zabs (y_v)) <= ((Zabs (b)) ÷ (Zgcd (b) ((a % ( b ) ))) ))) (PreH7 : (b <> 0)) (PreH8 : (INT_MIN < a)) (PreH9 : (a <= INT_MAX)) (PreH10 : (INT_MIN < b)) (PreH11 : (b <= INT_MAX)),
  (retval = (Zgcd (a) (b)))
.

Definition exgcd_return_wit_4 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((x) # Int  |-> (-1))
  **  ((y) # Int  |-> 0)
|--
  EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
) \/
(
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs ((-1))) <= 1) ”
  &&  “ (((a * (-1) ) + (0 * 0 ) ) = (Zgcd (a) (0))) ”
  &&  “ (retval = (Zgcd (a) (0))) ”
  &&  emp
).

Definition exgcd_return_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((Zabs ((-1))) <= 1)
.

Definition exgcd_return_wit_4_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  (((a * (-1) ) + (0 * 0 ) ) = (Zgcd (a) (0)))
.

Definition exgcd_return_wit_4_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a < 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  (retval = (Zgcd (a) (0)))
.

Definition exgcd_return_wit_5 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  ((x) # Int  |-> 0)
  **  ((y) # Int  |-> 0)
|--
  EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
) \/
(
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs (0)) <= 1) ”
  &&  “ (((0 * 0 ) + (0 * 0 ) ) = (Zgcd (0) (0))) ”
  &&  “ (retval = (Zgcd (0) (0))) ”
  &&  emp
).

Definition exgcd_return_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  ((Zabs (0)) <= 1)
.

Definition exgcd_return_wit_5_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  (((0 * 0 ) + (0 * 0 ) ) = (Zgcd (0) (0)))
.

Definition exgcd_return_wit_5_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a = 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  (retval = (Zgcd (0) (0)))
.

Definition exgcd_return_wit_6 :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a <> 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  ((x) # Int  |-> 1)
  **  ((y) # Int  |-> 0)
|--
  EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
) \/
(
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a <> 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  TT && emp 
|--
  “ ((Zabs (1)) <= 1) ”
  &&  “ (((a * 1 ) + (0 * 0 ) ) = (Zgcd (a) (0))) ”
  &&  “ (retval = (Zgcd (a) (0))) ”
  &&  emp
).

Definition exgcd_return_wit_6_split_goal_1 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a <> 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  ((Zabs (1)) <= 1)
.

Definition exgcd_return_wit_6_split_goal_2 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a <> 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  (((a * 1 ) + (0 * 0 ) ) = (Zgcd (a) (0)))
.

Definition exgcd_return_wit_6_split_goal_3 :=
forall (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval = (Zabs (a)))) (PreH2 : (a <> 0)) (PreH3 : (a >= 0)) (PreH4 : (b = 0)) (PreH5 : (INT_MIN < a)) (PreH6 : (a <= INT_MAX)) (PreH7 : (INT_MIN < b)) (PreH8 : (b <= INT_MAX)),
  (retval = (Zgcd (a) (0)))
.

Definition exgcd_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a < 0)) (PreH2 : (b = 0)) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)),
  ((x) # Int  |-> (-1))
  **  ((y) # Int  |-> 0)
|--
  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (a < 0) ”
  &&  “ (b = 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |-> (-1))
  **  ((y) # Int  |-> 0)
.

Definition exgcd_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a = 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((x) # Int  |-> 0)
  **  ((y) # Int  |-> 0)
|--
  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (a = 0) ”
  &&  “ (a >= 0) ”
  &&  “ (b = 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |-> 0)
  **  ((y) # Int  |-> 0)
.

Definition exgcd_partial_solve_wit_3 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (a <> 0)) (PreH2 : (a >= 0)) (PreH3 : (b = 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((x) # Int  |-> 1)
  **  ((y) # Int  |-> 0)
|--
  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (a <> 0) ”
  &&  “ (a >= 0) ”
  &&  “ (b = 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |-> 1)
  **  ((y) # Int  |-> 0)
.

Definition exgcd_partial_solve_wit_4_pure :=
(
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ ((a % ( b ) ) <= INT_MAX) ”
  &&  “ (INT_MIN < (a % ( b ) )) ”
) \/
(
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (INT_MIN < (a % ( b ) )) ”
  &&  “ ((a % ( b ) ) <= INT_MAX) ”
).

Definition exgcd_partial_solve_wit_4_pure_split_goal_1 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (INT_MIN < (a % ( b ) )) ”
.

Definition exgcd_partial_solve_wit_4_pure_split_goal_2 :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b >= INT_MIN)) (PreH2 : (a >= INT_MIN)) (PreH3 : (b <> 0)) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)),
  ((( &( "g" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ ((a % ( b ) ) <= INT_MAX) ”
.

Definition exgcd_partial_solve_wit_4_aux :=
forall (a: Z) (b: Z) (x: Z) (y: Z)  (PreH1 : (b <> 0)) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)),
  ((x) # Int  |->_)
  **  ((y) # Int  |->_)
|--
  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (INT_MIN < (a % ( b ) )) ”
  &&  “ ((a % ( b ) ) <= INT_MAX) ”
  &&  “ (b <> 0) ”
  &&  “ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((y) # Int  |->_)
  **  ((x) # Int  |->_)
.

Definition exgcd_partial_solve_wit_4 := exgcd_partial_solve_wit_4_pure -> exgcd_partial_solve_wit_4_aux.

(* Shallow FunAssertion specs for exgcd. *)
Definition exgcd_sig : FuncSig := ([i32; i32;  * i32;  * i32], i32)%ctype.

Definition exgcd_Proof : naive_C_Rules.Spec exgcd_sig :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
(orp
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v))
(orp
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))
  (EX (x_v_3: Z)  (y_v_3: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_3 ) + (b * y_v_3 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_3)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_3)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_3)
  **  ((y) # Int  |-> y_v_3)))))
  F.

Definition exgcd_Inter : naive_C_Rules.Spec exgcd_sig :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.

Definition exgcd_Proof_entail_Inter :=
forall (a: Z) (b: Z) (x: Z) (y: Z) ,
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_))
|--
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_))
  **
  (ALL (retval: Z),
(orp
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v_2)) <= 1) ”
  &&  “ (y_v_2 = 0) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))
(orp
  (EX (x_v_3: Z)  (y_v_3: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_3 ) + (b * y_v_3 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_3 = 0) ”
  &&  “ ((Zabs (y_v_3)) <= 1) ”
  &&  ((x) # Int  |-> x_v_3)
  **  ((y) # Int  |-> y_v_3))
  (EX (x_v_4: Z)  (y_v_4: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_4 ) + (b * y_v_4 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_4)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_4)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_4)
  **  ((y) # Int  |-> y_v_4))))
  -*
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
.

Module Type VC_Correct.


Axiom proof_of_exgcd_safety_wit_1 : exgcd_safety_wit_1.
Axiom proof_of_exgcd_safety_wit_2 : exgcd_safety_wit_2.
Axiom proof_of_exgcd_safety_wit_3 : exgcd_safety_wit_3.
Axiom proof_of_exgcd_safety_wit_4 : exgcd_safety_wit_4.
Axiom proof_of_exgcd_safety_wit_5 : exgcd_safety_wit_5.
Axiom proof_of_exgcd_safety_wit_6 : exgcd_safety_wit_6.
Axiom proof_of_exgcd_safety_wit_7 : exgcd_safety_wit_7.
Axiom proof_of_exgcd_safety_wit_8 : exgcd_safety_wit_8.
Axiom proof_of_exgcd_safety_wit_9 : exgcd_safety_wit_9.
Axiom proof_of_exgcd_safety_wit_10 : exgcd_safety_wit_10.
Axiom proof_of_exgcd_safety_wit_11 : exgcd_safety_wit_11.
Axiom proof_of_exgcd_safety_wit_12 : exgcd_safety_wit_12.
Axiom proof_of_exgcd_safety_wit_13 : exgcd_safety_wit_13.
Axiom proof_of_exgcd_safety_wit_14 : exgcd_safety_wit_14.
Axiom proof_of_exgcd_safety_wit_15 : exgcd_safety_wit_15.
Axiom proof_of_exgcd_safety_wit_16 : exgcd_safety_wit_16.
Axiom proof_of_exgcd_safety_wit_17 : exgcd_safety_wit_17.
Axiom proof_of_exgcd_safety_wit_18 : exgcd_safety_wit_18.
Axiom proof_of_exgcd_safety_wit_19 : exgcd_safety_wit_19.
Axiom proof_of_exgcd_safety_wit_20 : exgcd_safety_wit_20.
Axiom proof_of_exgcd_return_wit_1 : exgcd_return_wit_1.
Axiom proof_of_exgcd_return_wit_2 : exgcd_return_wit_2.
Axiom proof_of_exgcd_return_wit_3 : exgcd_return_wit_3.
Axiom proof_of_exgcd_return_wit_4 : exgcd_return_wit_4.
Axiom proof_of_exgcd_return_wit_5 : exgcd_return_wit_5.
Axiom proof_of_exgcd_return_wit_6 : exgcd_return_wit_6.
Axiom proof_of_exgcd_partial_solve_wit_1 : exgcd_partial_solve_wit_1.
Axiom proof_of_exgcd_partial_solve_wit_2 : exgcd_partial_solve_wit_2.
Axiom proof_of_exgcd_partial_solve_wit_3 : exgcd_partial_solve_wit_3.
Axiom proof_of_exgcd_partial_solve_wit_4_pure : exgcd_partial_solve_wit_4_pure.
Axiom proof_of_exgcd_partial_solve_wit_4 : exgcd_partial_solve_wit_4.
Axiom proof_of_exgcd_Proof_entail_Inter : exgcd_Proof_entail_Inter.

End VC_Correct.
