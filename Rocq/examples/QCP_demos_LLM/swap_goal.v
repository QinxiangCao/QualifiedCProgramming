From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Module Specs.
Module swap_test2.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (EX (x_v: Z) ,
  “ (x = y) ”
  &&  “ (x_v = 1) ”
  &&  ((x) # Int  |-> x_v)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (EX (y_v: Z) ,
  “ (y_v = 1) ”
  &&  ((y) # Int  |-> y_v)))
  F.
End swap_test2.
Module swap_test1.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (x <> y) ”
  &&  “ (x_v = 1) ”
  &&  “ (y_v = 2) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (EX (y_v_2: Z)  (x_v_2: Z) ,
  “ (y_v_2 = 1) ”
  &&  “ (x_v_2 = 2) ”
  &&  ((y) # Int  |-> y_v_2)
  **  ((x) # Int  |-> x_v_2)))
  F.
End swap_test1.
Module swap.
Definition neq : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as px), (_ as py)) =>
  (((px) # Int  |-> x)
  **  ((py) # Int  |-> y)))
  (fun '((_ as px), (_ as py)) (_ : unit) =>
  (((px) # Int  |-> y)
  **  ((py) # Int  |-> x)))
  F.
Definition eq : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as px), (_ as py)) =>
  (“ (px = py) ”
  &&  ((px) # Int  |-> x)))
  (fun '((_ as px), (_ as py)) (_ : unit) =>
  (((px) # Int  |-> x)))
  F.
End swap.
End Specs.

Module FnPtrSpec.
Module swap_test2.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_test2" ) ) Specs.swap_test2.default.
End swap_test2.
Module swap_test1.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_test1" ) ) Specs.swap_test1.default.
End swap_test1.
Module swap.
Definition neq : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.neq.
Definition eq : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.eq.
End swap.
End FnPtrSpec.

(*----- Function swap -----*)

Definition swap_return_wit_1_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((py) # Int  |-> x)
|--
  ((px) # Int  |-> x)
.

Definition swap_return_wit_2_neq :=
forall (x: Z) (y: Z) (px: Z) (py: Z) ,
  ((px) # Int  |-> y)
  **  ((py) # Int  |-> x)
|--
  ((px) # Int  |-> y)
  **  ((py) # Int  |-> x)
.

Definition swap_partial_solve_wit_1_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((px) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((py) # Int  |-> x)
.

Definition swap_partial_solve_wit_2_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((py) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((px) # Int  |->_)
.

Definition swap_partial_solve_wit_3_eq :=
forall (x: Z) (px: Z) (py: Z)  (PreH1 : (px = py)),
  ((px) # Int  |-> x)
|--
  “ (px = py) ”
  &&  ((py) # Int  |->_)
.

(*----- Function swap_test1 -----*)

Definition swap_test1_return_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z) (y_v: Z)  (PreH1 : (x <> y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)),
  ((x) # Int  |-> y_v)
  **  ((y) # Int  |-> x_v)
|--
  EX (y_v_2: Z)  (x_v_2: Z) ,
  “ (y_v_2 = 1) ”
  &&  “ (x_v_2 = 2) ”
  &&  ((y) # Int  |-> y_v_2)
  **  ((x) # Int  |-> x_v_2)
.

Definition swap_test1_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z) (y_v: Z)  (PreH1 : (x <> y)) (PreH2 : (x_v = 1)) (PreH3 : (y_v = 2)),
  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
|--
  “ (x <> y) ”
  &&  “ (x_v = 1) ”
  &&  “ (y_v = 2) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)
.

(*----- Function swap_test2 -----*)

Definition swap_test2_return_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z)  (PreH1 : (x = y)) (PreH2 : (x_v = 1)),
  ((x) # Int  |-> x_v)
|--
  EX (y_v: Z) ,
  “ (y_v = 1) ”
  &&  ((y) # Int  |-> y_v)
.

Definition swap_test2_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (x_v: Z)  (PreH1 : (x = y)) (PreH2 : (x_v = 1)),
  ((x) # Int  |-> x_v)
|--
  “ (x = y) ”
  &&  “ (x = y) ”
  &&  “ (x_v = 1) ”
  &&  ((x) # Int  |-> x_v)
.

Module Type VC_Correct.


Axiom proof_of_swap_return_wit_1_eq : swap_return_wit_1_eq.
Axiom proof_of_swap_return_wit_2_neq : swap_return_wit_2_neq.
Axiom proof_of_swap_partial_solve_wit_1_eq : swap_partial_solve_wit_1_eq.
Axiom proof_of_swap_partial_solve_wit_2_eq : swap_partial_solve_wit_2_eq.
Axiom proof_of_swap_partial_solve_wit_3_eq : swap_partial_solve_wit_3_eq.
Axiom proof_of_swap_test1_return_wit_1 : swap_test1_return_wit_1.
Axiom proof_of_swap_test1_partial_solve_wit_1 : swap_test1_partial_solve_wit_1.
Axiom proof_of_swap_test2_return_wit_1 : swap_test2_return_wit_1.
Axiom proof_of_swap_test2_partial_solve_wit_1 : swap_test2_partial_solve_wit_1.

End VC_Correct.
