From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module add1_3.
Definition default : naive_C_Rules.Spec ([ *  * i32], void)%ctype :=
  fun F =>
ALL (v: Z),
HoareFun ([ *  * i32], void)%ctype
  (fun x =>
  (EX (x_v: Z) ,
  “ (INT_MIN <= v) ”
  &&  “ (v < INT_MAX) ”
  &&  ((x) # Ptr  |-> x_v)
  **  ((x_v) # Int  |-> v)))
  (fun x (_ : unit) =>
  (EX (x_v_2: Z)  (x_v_v: Z) ,
  “ (x_v_v = (v + 1 )) ”
  &&  ((x) # Ptr  |-> x_v_2)
  **  ((x_v_2) # Int  |-> x_v_v)))
  F.
End add1_3.
Module add1_2.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun x =>
  (“ (INT_MIN <= v) ”
  &&  “ (v < INT_MAX) ”
  &&  ((x) # Int  |-> v)))
  (fun x (_ : unit) =>
  (EX (x_v: Z) ,
  “ (x_v = (v + 1 )) ”
  &&  ((x) # Int  |-> x_v)))
  F.
End add1_2.
Module add1_1.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN <= x) ”
  &&  “ (x < INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (x + 1 )) ”
  &&  emp))
  F.
End add1_1.
Module slow_add.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (x + y )) ”
  &&  emp))
  F.
End slow_add.
Module add.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (x + y )) ”
  &&  emp))
  F.
End add.
End Specs.

Module FnPtrSpec.
Module add1_3.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_3" ) ) Specs.add1_3.default.
End add1_3.
Module add1_2.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_2" ) ) Specs.add1_2.default.
End add1_2.
Module add1_1.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_1" ) ) Specs.add1_1.default.
End add1_1.
Module slow_add.
Definition default : Assertion :=
  func_ptr_spec ( &( "slow_add" ) ) Specs.slow_add.default.
End slow_add.
Module add.
Definition default : Assertion :=
  func_ptr_spec ( &( "add" ) ) Specs.add.default.
End add.
End FnPtrSpec.

(*----- Function add -----*)

Definition add_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100)) (PreH3 : (0 <= y)) (PreH4 : (y <= 100)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x + y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + y )) ”
.

Definition add_return_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100)) (PreH3 : (0 <= y)) (PreH4 : (y <= 100)),
  TT && emp 
|--
  “ ((x + y ) = (x + y )) ”
  &&  emp
.

(*----- Function slow_add -----*)

Definition slow_add_safety_wit_1 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (0 <= x_2)) (PreH2 : (x_2 <= 100)) (PreH3 : (0 <= y_2)) (PreH4 : (y_2 <= 200)) (PreH5 : ((x_2 + y_2 ) = (x + y ))) (PreH6 : (0 <= x)) (PreH7 : (x <= 100)) (PreH8 : (0 <= y)) (PreH9 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition slow_add_safety_wit_2 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ ((x_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x_2 - 1 )) ”
.

Definition slow_add_safety_wit_3 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition slow_add_safety_wit_4 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> (x_2 - 1 ))
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ ((y_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y_2 + 1 )) ”
.

Definition slow_add_safety_wit_5 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  ((( &( "x" ) )) # Int  |-> (x_2 - 1 ))
  **  ((( &( "y" ) )) # Int  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition slow_add_entail_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 100)) (PreH3 : (0 <= y)) (PreH4 : (y <= 100)),
  TT && emp 
|--
  “ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 200) ”
  &&  “ ((x + y ) = (x + y )) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp
.

Definition slow_add_entail_wit_2 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 > 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  TT && emp 
|--
  “ (0 <= (x_2 - 1 )) ”
  &&  “ ((x_2 - 1 ) <= 100) ”
  &&  “ (0 <= (y_2 + 1 )) ”
  &&  “ ((y_2 + 1 ) <= 200) ”
  &&  “ (((x_2 - 1 ) + (y_2 + 1 ) ) = (x + y )) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp
.

Definition slow_add_return_wit_1 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x_2 <= 0)) (PreH2 : (0 <= x_2)) (PreH3 : (x_2 <= 100)) (PreH4 : (0 <= y_2)) (PreH5 : (y_2 <= 200)) (PreH6 : ((x_2 + y_2 ) = (x + y ))) (PreH7 : (0 <= x)) (PreH8 : (x <= 100)) (PreH9 : (0 <= y)) (PreH10 : (y <= 100)),
  TT && emp 
|--
  “ (y_2 = (x + y )) ”
  &&  emp
.

(*----- Function add1_1 -----*)

Definition add1_1_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition add1_1_safety_wit_2 :=
forall (x: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add1_1_return_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN <= x)) (PreH2 : (x < INT_MAX)),
  TT && emp 
|--
  “ ((x + 1 ) = (x + 1 )) ”
  &&  emp
.

(*----- Function add1_2 -----*)

Definition add1_2_safety_wit_1 :=
forall (v: Z) (x: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((x) # Int  |-> v)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition add1_2_safety_wit_2 :=
forall (v: Z) (x: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((x) # Int  |-> v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add1_2_return_wit_1 :=
forall (v: Z) (x: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((x) # Int  |-> (v + 1 ))
|--
  EX (x_v: Z) ,
  “ (x_v = (v + 1 )) ”
  &&  ((x) # Int  |-> x_v)
.

(*----- Function add1_3 -----*)

Definition add1_3_safety_wit_1 :=
forall (v: Z) (x: Z) (x_v: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((x) # Ptr  |-> x_v)
  **  ((x_v) # Int  |-> v)
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition add1_3_safety_wit_2 :=
forall (v: Z) (x: Z) (x_v: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((x) # Ptr  |-> x_v)
  **  ((x_v) # Int  |-> v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition add1_3_return_wit_1 :=
forall (v: Z) (x: Z) (x_v: Z)  (PreH1 : (INT_MIN <= v)) (PreH2 : (v < INT_MAX)),
  ((x) # Ptr  |-> x_v)
  **  ((x_v) # Int  |-> (v + 1 ))
|--
  EX (x_v_2: Z)  (x_v_v: Z) ,
  “ (x_v_v = (v + 1 )) ”
  &&  ((x) # Ptr  |-> x_v_2)
  **  ((x_v_2) # Int  |-> x_v_v)
.

Module Type VC_Correct.


Axiom proof_of_add_safety_wit_1 : add_safety_wit_1.
Axiom proof_of_add_return_wit_1 : add_return_wit_1.
Axiom proof_of_slow_add_safety_wit_1 : slow_add_safety_wit_1.
Axiom proof_of_slow_add_safety_wit_2 : slow_add_safety_wit_2.
Axiom proof_of_slow_add_safety_wit_3 : slow_add_safety_wit_3.
Axiom proof_of_slow_add_safety_wit_4 : slow_add_safety_wit_4.
Axiom proof_of_slow_add_safety_wit_5 : slow_add_safety_wit_5.
Axiom proof_of_slow_add_entail_wit_1 : slow_add_entail_wit_1.
Axiom proof_of_slow_add_entail_wit_2 : slow_add_entail_wit_2.
Axiom proof_of_slow_add_return_wit_1 : slow_add_return_wit_1.
Axiom proof_of_add1_1_safety_wit_1 : add1_1_safety_wit_1.
Axiom proof_of_add1_1_safety_wit_2 : add1_1_safety_wit_2.
Axiom proof_of_add1_1_return_wit_1 : add1_1_return_wit_1.
Axiom proof_of_add1_2_safety_wit_1 : add1_2_safety_wit_1.
Axiom proof_of_add1_2_safety_wit_2 : add1_2_safety_wit_2.
Axiom proof_of_add1_2_return_wit_1 : add1_2_return_wit_1.
Axiom proof_of_add1_3_safety_wit_1 : add1_3_safety_wit_1.
Axiom proof_of_add1_3_safety_wit_2 : add1_3_safety_wit_2.
Axiom proof_of_add1_3_return_wit_1 : add1_3_return_wit_1.

End VC_Correct.
