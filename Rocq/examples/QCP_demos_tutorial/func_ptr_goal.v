From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import func_ptr_c_program.
From SimpleC.EE.QCP_demos_tutorial Require Import func_ptr_c_program_spec.
Import func_ptr_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function inc -----*)

Definition inc_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x < INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition inc_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition inc_return_wit_1 :=
forall (x: Z)  (PreH1 : (x < INT_MAX)),
  TT && emp 
|--
  “ ((x + 1 ) = (x + 1 )) ”
  &&  emp
.

(*----- Function apply_twice -----*)

Definition apply_twice_return_wit_1 :=
forall (x: Z) (step: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (retval + 1 ))) (PreH2 : (retval = (x + 1 ))) (PreH3 : (x <= (INT_MAX - 2 ))),
(  TT && emp 
&&
(func_ptr_spec step (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_3 =>
  (“ (retval_3 = (v + 1 )) ”
  &&  emp))
  F)))
|--
  “ (retval_2 = (x + 2 )) ”
  &&  emp
.

Definition apply_twice_partial_solve_wit_1 :=
forall (x: Z) (step: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  TT && emp 
&&
(func_ptr_spec step (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + 1 )) ”
  &&  emp))
  F)))
|--
(  “ (x < INT_MAX) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  emp
&&
(func_ptr_spec step (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + 1 )) ”
  &&  emp))
  F)))
.

Definition apply_twice_partial_solve_wit_2 :=
forall (x: Z) (step: Z) (retval: Z)  (PreH1 : (retval = (x + 1 ))) (PreH2 : (x <= (INT_MAX - 2 ))),
(  TT && emp 
&&
(func_ptr_spec step (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_2 =>
  (“ (retval_2 = (v + 1 )) ”
  &&  emp))
  F)))
|--
(  “ (retval < INT_MAX) ”
  &&  “ (retval = (x + 1 )) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  emp
&&
(func_ptr_spec step (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_2 =>
  (“ (retval_2 = (v + 1 )) ”
  &&  emp))
  F)))
.

(*----- Function add_two -----*)

Definition add_two_return_wit_1 :=
forall (x: Z) (retval: Z)  (PreH1 : (retval = (x + 2 ))) (PreH2 : (x <= (INT_MAX - 2 ))),
(  TT && emp 
&&
((FnPtrSpec.inc.default)
&&
(func_ptr_spec ( &( "inc" ) ) (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_2 =>
  (“ (retval_2 = (v + 1 )) ”
  &&  emp))
  F))))
|--
  “ (retval = (x + 2 )) ”
  &&  emp
.

Definition add_two_partial_solve_wit_1 :=
forall (x: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  TT && emp 
&&
((FnPtrSpec.inc.default)
&&
(func_ptr_spec ( &( "inc" ) ) (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + 1 )) ”
  &&  emp))
  F))))
|--
(  “ (x <= (INT_MAX - 2 )) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  emp
&&
((func_ptr_spec ( &( "inc" ) ) (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + 1 )) ”
  &&  emp))
  F))
&&
((FnPtrSpec.inc.default)
&&
(func_ptr_spec ( &( "inc" ) ) (fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + 1 )) ”
  &&  emp))
  F)))))
.

(*----- Function inc_cell -----*)

Definition inc_cell_safety_wit_1 :=
forall (x: Z) (p: Z)  (PreH1 : (x < INT_MAX)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((p) # Int  |-> x)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition inc_cell_safety_wit_2 :=
forall (x: Z) (p: Z)  (PreH1 : (x < INT_MAX)),
  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((p) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition inc_cell_return_wit_1 :=
forall (x: Z) (p: Z)  (PreH1 : (x < INT_MAX)),
  ((p) # Int  |-> (x + 1 ))
|--
  ((p) # Int  |-> (x + 1 ))
.

(*----- Function apply_twice_cell -----*)

Definition apply_twice_cell_return_wit_1 :=
forall (x: Z) (p: Z) (step: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  ((p) # Int  |-> ((x + 1 ) + 1 ))
&&
(func_ptr_spec step (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))
|--
  ((p) # Int  |-> (x + 2 ))
.

Definition apply_twice_cell_partial_solve_wit_1 :=
forall (x: Z) (p: Z) (step: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  ((p) # Int  |-> x)
&&
(func_ptr_spec step (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))
|--
(  “ (x < INT_MAX) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  ((p) # Int  |-> x)
&&
(func_ptr_spec step (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))
.

Definition apply_twice_cell_partial_solve_wit_2 :=
forall (x: Z) (p: Z) (step: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  ((p) # Int  |-> (x + 1 ))
&&
(func_ptr_spec step (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))
|--
(  “ ((x + 1 ) < INT_MAX) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  ((p) # Int  |-> (x + 1 ))
&&
(func_ptr_spec step (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))
.

(*----- Function add_two_cell_framed -----*)

Definition add_two_cell_framed_return_wit_1 :=
forall (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  ((p) # Int  |-> (x + 2 ))
  **  ((q) # Int  |-> y)
&&
((FnPtrSpec.inc_cell.default)
&&
(func_ptr_spec ( &( "inc_cell" ) ) (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F))))
|--
  ((p) # Int  |-> (x + 2 ))
  **  ((q) # Int  |-> y)
.

Definition add_two_cell_framed_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x <= (INT_MAX - 2 ))),
(  ((p) # Int  |-> x)
  **  ((q) # Int  |-> y)
&&
((FnPtrSpec.inc_cell.default)
&&
(func_ptr_spec ( &( "inc_cell" ) ) (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F))))
|--
(  “ (x <= (INT_MAX - 2 )) ”
  &&  “ (x <= (INT_MAX - 2 )) ”
  &&  ((p) # Int  |-> x)
  **  ((q) # Int  |-> y)
&&
((func_ptr_spec ( &( "inc_cell" ) ) (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F))
&&
((FnPtrSpec.inc_cell.default)
&&
(func_ptr_spec ( &( "inc_cell" ) ) (fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F)))))
.

Module Type VC_Correct.


Axiom proof_of_inc_safety_wit_1 : inc_safety_wit_1.
Axiom proof_of_inc_safety_wit_2 : inc_safety_wit_2.
Axiom proof_of_inc_return_wit_1 : inc_return_wit_1.
Axiom proof_of_apply_twice_return_wit_1 : apply_twice_return_wit_1.
Axiom proof_of_apply_twice_partial_solve_wit_1 : apply_twice_partial_solve_wit_1.
Axiom proof_of_apply_twice_partial_solve_wit_2 : apply_twice_partial_solve_wit_2.
Axiom proof_of_add_two_return_wit_1 : add_two_return_wit_1.
Axiom proof_of_add_two_partial_solve_wit_1 : add_two_partial_solve_wit_1.
Axiom proof_of_inc_cell_safety_wit_1 : inc_cell_safety_wit_1.
Axiom proof_of_inc_cell_safety_wit_2 : inc_cell_safety_wit_2.
Axiom proof_of_inc_cell_return_wit_1 : inc_cell_return_wit_1.
Axiom proof_of_apply_twice_cell_return_wit_1 : apply_twice_cell_return_wit_1.
Axiom proof_of_apply_twice_cell_partial_solve_wit_1 : apply_twice_cell_partial_solve_wit_1.
Axiom proof_of_apply_twice_cell_partial_solve_wit_2 : apply_twice_cell_partial_solve_wit_2.
Axiom proof_of_add_two_cell_framed_return_wit_1 : add_two_cell_framed_return_wit_1.
Axiom proof_of_add_two_cell_framed_partial_solve_wit_1 : add_two_cell_framed_partial_solve_wit_1.

End VC_Correct.
