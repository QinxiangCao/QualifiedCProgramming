From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_auto_c_program.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_strategy_proof.
From SimpleC.EE.QCP_demos_human Require Import sll_auto_c_program_spec.
Import sll_auto_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_shape_lib.
Local Open Scope sac_scope.

(*----- Function sll_copy -----*)

Definition sll_copy_safety_wit_1 :=
forall (x: Z) ,
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (listrep x )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sll_copy_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x = 0)),
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (listrep x )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sll_copy_entail_wit_1 :=
forall (x: Z) (x_2: Z) (y: Z) (retval: Z) (retval_next: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (x <> 0)),
  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
|--
  EX (v: Z)  (t_next: Z) ,
  “ (retval <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (retval) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x y )
  **  (listrep y )
  **  (lseg retval retval )
.

Definition sll_copy_entail_wit_2 :=
forall (x: Z) (retval: Z) (retval_next: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (y: Z) (x_2: Z) (y_2: Z) (retval_2: Z) (retval_next_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next_2 = 0)) (PreH3 : (t <> 0)) (PreH4 : (t_next = 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval_next = 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)),
  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_next_2)
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (lseg y t )
|--
  EX (v_2: Z)  (t_next_2: Z) ,
  “ (retval_2 <> 0) ”
  &&  “ (t_next_2 = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next_2)
  **  ((&(((RE_const (retval_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v_2)
  **  (lseg x y_2 )
  **  (listrep y_2 )
  **  (lseg y retval_2 )
.

Definition sll_copy_return_wit_1 :=
forall (x: Z) (retval: Z) (retval_next: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (y: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (x <> 0)) (PreH6 : (p = 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (listrep p )
  **  (lseg y t )
|--
  (listrep y )
  **  (listrep x )
.

Definition sll_copy_return_wit_2 :=
forall (x: Z)  (PreH1 : (x = 0)),
  (listrep x )
|--
  (listrep 0 )
  **  (listrep x )
.

Definition sll_copy_partial_solve_wit_1 :=
forall (x: Z)  (PreH1 : (x <> 0)),
  (listrep x )
|--
  EX (x_2: Z)  (y: Z) ,
  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
.

Definition sll_copy_partial_solve_wit_2 :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x <> 0)),
  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
|--
  “ (x_2 = x_2) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
.

Definition sll_copy_partial_solve_wit_3 :=
forall (x: Z) (retval: Z) (retval_next: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (y: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (listrep p )
  **  (lseg y t )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (t <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (lseg y t )
.

Definition sll_copy_partial_solve_wit_4 :=
forall (x: Z) (retval: Z) (retval_next: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)),
  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (lseg y t )
|--
  “ (x_2 = x_2) ”
  &&  “ (t <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (p) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  (lseg x p )
  **  (lseg y t )
.

(*----- Function sll_free -----*)

Definition sll_free_entail_wit_1 :=
forall (x: Z) ,
  (listrep x )
|--
  (listrep x )
.

Definition sll_free_entail_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (listrep y )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  (listrep y )
  **  ((( &( "y" ) )) # Ptr  |->_)
.

Definition sll_free_return_wit_1 :=
forall (x: Z)  (PreH1 : (x = 0)),
  (listrep x )
|--
  TT && emp 
.

Definition sll_free_partial_solve_wit_1 :=
forall (x: Z)  (PreH1 : (x <> 0)),
  (listrep x )
|--
  EX (x_2: Z)  (y: Z) ,
  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
.

Definition sll_free_partial_solve_wit_2 :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x <> 0)),
  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
|--
  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y )
.

(*----- Function reverse -----*)

Definition reverse_safety_wit_1 :=
forall (p: Z) ,
  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (listrep p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_entail_wit_1 :=
forall (p: Z) ,
  (listrep p )
|--
  (listrep 0 )
  **  (listrep p )
.

Definition reverse_entail_wit_2 :=
forall (w: Z) (v: Z) (x: Z) (y: Z)  (PreH1 : (v <> 0)),
  ((&(((RE_const (v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> w)
  **  (listrep y )
  **  ((&(((RE_const (v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (listrep w )
|--
  (listrep v )
  **  (listrep y )
.

Definition reverse_return_wit_1 :=
forall (w: Z) (v: Z)  (PreH1 : (v = 0)),
  (listrep w )
  **  (listrep v )
|--
  (listrep w )
.

Definition reverse_partial_solve_wit_1 :=
forall (w: Z) (v: Z)  (PreH1 : (v <> 0)),
  (listrep w )
  **  (listrep v )
|--
  EX (x: Z)  (y: Z) ,
  “ (v <> 0) ”
  &&  ((&(((RE_const (v) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y )
  **  ((&(((RE_const (v) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x)
  **  (listrep w )
.

(*----- Function append -----*)

Definition append_safety_wit_1 :=
forall (x: Z) (y: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (listrep x )
  **  (listrep y )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_entail_wit_1 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x <> 0)),
  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
|--
  EX (w: Z) ,
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w)
  **  (listrep y )
  **  (listrep y_2 )
  **  (lseg x x )
.

Definition append_entail_wit_2 :=
forall (x: Z) (w: Z) (t: Z) (u: Z) (y: Z) (x_2: Z) (x_3: Z) (y_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)),
  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w)
  **  (listrep y )
  **  (lseg x_2 t )
|--
  EX (w_2: Z) ,
  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w_2)
  **  (listrep y )
  **  (listrep y_2 )
  **  (lseg x_2 u )
.

Definition append_return_wit_1 :=
forall (x: Z) (w: Z) (t: Z) (u: Z) (y: Z) (x_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u = 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w)
  **  (listrep y )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  (listrep x_2 )
.

Definition append_return_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 0)),
  (listrep x )
  **  (listrep y )
|--
  (listrep y )
.

Definition append_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (listrep x )
  **  (listrep y )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
.

Definition append_partial_solve_wit_2 :=
forall (x: Z) (w: Z) (t: Z) (u: Z) (y: Z) (x_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w)
  **  (listrep y )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  EX (x_3: Z)  (y_2: Z) ,
  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> w)
  **  (listrep y )
  **  (lseg x_2 t )
.

(*----- Function merge -----*)

Definition merge_safety_wit_1 :=
forall (x: Z) (y: Z) ,
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "z" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (listrep x )
  **  (listrep y )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_safety_wit_2 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z) (x_3: Z) (y_2: Z) (x_4: Z) (y_3: Z)  (PreH1 : (y = t)) (PreH2 : (x_2 <> 0)) (PreH3 : (x <> 0)) (PreH4 : (y <> 0)),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y_3 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "t" ) )) # Ptr  |-> y_2)
  **  ((( &( "x" ) )) # Ptr  |-> x_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (lseg z x_2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition merge_entail_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (listrep x )
  **  (listrep y )
|--
  “ (y = y) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  (lseg x x )
  **  (listrep x )
  **  (listrep y )
.

Definition merge_entail_wit_2 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z) (x_3: Z) (y_2: Z) (x_4: Z) (y_3: Z)  (PreH1 : (y_3 <> 0)) (PreH2 : (y = t)) (PreH3 : (x_2 <> 0)) (PreH4 : (x <> 0)) (PreH5 : (y <> 0)),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y_3 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (lseg z x_2 )
|--
  “ (y_2 = y_2) ”
  &&  “ (y_3 <> 0) ”
  &&  “ (x <> 0) ”
  &&  (lseg z y_3 )
  **  (listrep y_3 )
  **  (listrep y_2 )
.

Definition merge_return_wit_1 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z)  (PreH1 : (y = t)) (PreH2 : (x_2 <> 0)) (PreH3 : (x <> 0)) (PreH4 : (y = 0)),
  (lseg z x_2 )
  **  (listrep x_2 )
  **  (listrep y )
|--
  (listrep z )
.

Definition merge_return_wit_2 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z) (x_3: Z) (y_2: Z) (x_4: Z) (y_3: Z)  (PreH1 : (y_3 = 0)) (PreH2 : (y = t)) (PreH3 : (x_2 <> 0)) (PreH4 : (x <> 0)) (PreH5 : (y <> 0)),
  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y_3 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (lseg z x_2 )
|--
  (listrep z )
.

Definition merge_return_wit_3 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 0)),
  (listrep x )
  **  (listrep y )
|--
  (listrep y )
.

Definition merge_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z)  (PreH1 : (y = t)) (PreH2 : (x_2 <> 0)) (PreH3 : (x <> 0)) (PreH4 : (y <> 0)),
  (lseg z x_2 )
  **  (listrep x_2 )
  **  (listrep y )
|--
  EX (x_3: Z)  (y_2: Z) ,
  “ (y = t) ”
  &&  “ (x_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (lseg z x_2 )
  **  (listrep x_2 )
.

Definition merge_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (t: Z) (x_2: Z) (z: Z) (x_3: Z) (y_2: Z)  (PreH1 : (y = t)) (PreH2 : (x_2 <> 0)) (PreH3 : (x <> 0)) (PreH4 : (y <> 0)),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (lseg z x_2 )
  **  (listrep x_2 )
|--
  EX (x_4: Z)  (y_3: Z) ,
  “ (y = t) ”
  &&  “ (x_2 <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_3 )
  **  ((&(((RE_const (x_2) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  (lseg z x_2 )
.

(*----- Function multi_append -----*)

Definition multi_append_safety_wit_1 :=
forall (x: Z) (y: Z) (z: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (listrep x )
  **  (listrep y )
  **  (listrep z )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_append_entail_wit_1 :=
forall (x: Z) (y: Z) (z: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x <> 0)),
  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  (listrep z )
|--
  EX (v: Z) ,
  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y )
  **  (listrep z )
  **  (listrep y_2 )
  **  (lseg x x )
.

Definition multi_append_entail_wit_2 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (z: Z) (x_2: Z) (x_3: Z) (y_2: Z) (x_4: Z) (y_3: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)) (PreH4 : (y <> 0)),
  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_3 )
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep z )
  **  (lseg x_2 t )
|--
  EX (v_2: Z) ,
  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v_2)
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_2 )
  **  (listrep z )
  **  (listrep y_3 )
  **  (lseg x_2 u )
.

Definition multi_append_return_wit_1 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (x_2: Z) (retval: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u = 0)),
  (listrep retval )
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  (lseg x_2 t )
|--
  (listrep x_2 )
.

Definition multi_append_return_wit_2 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (x_2: Z) (retval: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)) (PreH4 : (y = 0)),
  (listrep retval )
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> retval)
  **  (lseg x_2 t )
|--
  (listrep x_2 )
.

Definition multi_append_return_wit_3 :=
forall (x: Z) (retval: Z)  (PreH1 : (x = 0)),
  (listrep retval )
|--
  (listrep retval )
.

Definition multi_append_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x = 0)),
  (listrep x )
  **  (listrep y )
  **  (listrep z )
|--
  “ (x = 0) ”
  &&  (listrep y )
  **  (listrep z )
.

Definition multi_append_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x <> 0)),
  (listrep x )
  **  (listrep y )
  **  (listrep z )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (x <> 0) ”
  &&  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (x) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_2)
  **  (listrep y )
  **  (listrep z )
.

Definition multi_append_partial_solve_wit_3 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (z: Z) (x_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)) (PreH4 : (y <> 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep y )
  **  (listrep z )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  EX (x_3: Z)  (y_2: Z) ,
  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_2)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep z )
  **  (listrep u )
  **  (lseg x_2 t )
.

Definition multi_append_partial_solve_wit_4 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (z: Z) (x_2: Z) (x_3: Z) (y_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)) (PreH4 : (y <> 0)),
  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep z )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  EX (x_4: Z)  (y_3: Z) ,
  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y_3)
  **  (listrep y_3 )
  **  ((&(((RE_const (u) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_4)
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (listrep y_2 )
  **  ((&(((RE_const (y) (FET_struct "list"))) ->ₛ "data")) # Int  |-> x_3)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> y)
  **  (listrep z )
  **  (lseg x_2 t )
.

Definition multi_append_partial_solve_wit_5 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (z: Z) (x_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u <> 0)) (PreH4 : (y = 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (listrep y )
  **  (listrep z )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y = 0) ”
  &&  (listrep u )
  **  (listrep z )
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (lseg x_2 t )
.

Definition multi_append_partial_solve_wit_6 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (y: Z) (z: Z) (x_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (x <> 0)) (PreH3 : (u = 0)),
  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (listrep y )
  **  (listrep z )
  **  (listrep u )
  **  (lseg x_2 t )
|--
  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u = 0) ”
  &&  (listrep y )
  **  (listrep z )
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "data")) # Int  |-> v)
  **  ((&(((RE_const (t) (FET_struct "list"))) ->ₛ "next")) # Ptr  |-> u)
  **  (lseg x_2 t )
.

Module Type VC_Correct.

Include sll_shape_Strategy_Correct.

Axiom proof_of_sll_copy_safety_wit_1 : sll_copy_safety_wit_1.
Axiom proof_of_sll_copy_safety_wit_2 : sll_copy_safety_wit_2.
Axiom proof_of_sll_copy_entail_wit_1 : sll_copy_entail_wit_1.
Axiom proof_of_sll_copy_entail_wit_2 : sll_copy_entail_wit_2.
Axiom proof_of_sll_copy_return_wit_1 : sll_copy_return_wit_1.
Axiom proof_of_sll_copy_return_wit_2 : sll_copy_return_wit_2.
Axiom proof_of_sll_copy_partial_solve_wit_1 : sll_copy_partial_solve_wit_1.
Axiom proof_of_sll_copy_partial_solve_wit_2 : sll_copy_partial_solve_wit_2.
Axiom proof_of_sll_copy_partial_solve_wit_3 : sll_copy_partial_solve_wit_3.
Axiom proof_of_sll_copy_partial_solve_wit_4 : sll_copy_partial_solve_wit_4.
Axiom proof_of_sll_free_entail_wit_1 : sll_free_entail_wit_1.
Axiom proof_of_sll_free_entail_wit_2 : sll_free_entail_wit_2.
Axiom proof_of_sll_free_return_wit_1 : sll_free_return_wit_1.
Axiom proof_of_sll_free_partial_solve_wit_1 : sll_free_partial_solve_wit_1.
Axiom proof_of_sll_free_partial_solve_wit_2 : sll_free_partial_solve_wit_2.
Axiom proof_of_reverse_safety_wit_1 : reverse_safety_wit_1.
Axiom proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Axiom proof_of_reverse_entail_wit_2 : reverse_entail_wit_2.
Axiom proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Axiom proof_of_reverse_partial_solve_wit_1 : reverse_partial_solve_wit_1.
Axiom proof_of_append_safety_wit_1 : append_safety_wit_1.
Axiom proof_of_append_entail_wit_1 : append_entail_wit_1.
Axiom proof_of_append_entail_wit_2 : append_entail_wit_2.
Axiom proof_of_append_return_wit_1 : append_return_wit_1.
Axiom proof_of_append_return_wit_2 : append_return_wit_2.
Axiom proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1.
Axiom proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2.
Axiom proof_of_merge_safety_wit_1 : merge_safety_wit_1.
Axiom proof_of_merge_safety_wit_2 : merge_safety_wit_2.
Axiom proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Axiom proof_of_merge_entail_wit_2 : merge_entail_wit_2.
Axiom proof_of_merge_return_wit_1 : merge_return_wit_1.
Axiom proof_of_merge_return_wit_2 : merge_return_wit_2.
Axiom proof_of_merge_return_wit_3 : merge_return_wit_3.
Axiom proof_of_merge_partial_solve_wit_1 : merge_partial_solve_wit_1.
Axiom proof_of_merge_partial_solve_wit_2 : merge_partial_solve_wit_2.
Axiom proof_of_multi_append_safety_wit_1 : multi_append_safety_wit_1.
Axiom proof_of_multi_append_entail_wit_1 : multi_append_entail_wit_1.
Axiom proof_of_multi_append_entail_wit_2 : multi_append_entail_wit_2.
Axiom proof_of_multi_append_return_wit_1 : multi_append_return_wit_1.
Axiom proof_of_multi_append_return_wit_2 : multi_append_return_wit_2.
Axiom proof_of_multi_append_return_wit_3 : multi_append_return_wit_3.
Axiom proof_of_multi_append_partial_solve_wit_1 : multi_append_partial_solve_wit_1.
Axiom proof_of_multi_append_partial_solve_wit_2 : multi_append_partial_solve_wit_2.
Axiom proof_of_multi_append_partial_solve_wit_3 : multi_append_partial_solve_wit_3.
Axiom proof_of_multi_append_partial_solve_wit_4 : multi_append_partial_solve_wit_4.
Axiom proof_of_multi_append_partial_solve_wit_5 : multi_append_partial_solve_wit_5.
Axiom proof_of_multi_append_partial_solve_wit_6 : multi_append_partial_solve_wit_6.

End VC_Correct.
