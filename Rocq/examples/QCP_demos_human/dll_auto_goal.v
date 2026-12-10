From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.dll_shape_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import dll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import dll_shape_strategy_proof.

Module Specs.
Module multi_rev.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as p), (_ as q)) =>
  ((dlistrep_shape p 0 )
  **  (dlistrep_shape q 0 )))
  (fun '((_ as p), (_ as q)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End multi_rev.
Module multi_merge.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), ((_ as y), (_ as z))) =>
  ((dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )))
  (fun '((_ as x), ((_ as y), (_ as z))) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End multi_merge.
Module merge.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (x_prev: Z),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((dlistrep_shape x x_prev )
  **  (dlistrep_shape y 0 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((dlistrep_shape retval x_prev )))
  F.
End merge.
Module iter_back_2.
Definition default : naive_C_Rules.Spec ([ *  * struct "list";  *  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (head_node: Z),
ALL (tail_node: Z),
ALL (tail_prev: Z),
HoareFun ([ *  * struct "list";  *  * struct "list"],  * struct "list")%ctype
  (fun '((_ as head), (_ as tail)) =>
  (“ (head_node <> 0) ”
  &&  “ (tail_node <> 0) ”
  &&  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dllseg_shape head_node 0 tail_prev tail_node )
  **  (dlistrep_shape tail_node tail_prev )))
  (fun '((_ as head), (_ as tail)) retval =>
  (((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dlistrep_shape retval 0 )))
  F.
End iter_back_2.
Module iter_back.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
ALL (l_prev: Z),
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as l), (_ as head)) =>
  (“ (head <> 0) ”
  &&  (dllseg_shape head 0 l_prev l )
  **  (dlistrep_shape l l_prev )))
  (fun '((_ as l), (_ as head)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End iter_back.
Module iter.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun l =>
  ((dlistrep_shape l 0 )))
  (fun l retval =>
  ((dlistrep_shape retval 0 )))
  F.
End iter.
Module append.
Definition default : naive_C_Rules.Spec ([ * struct "list";  * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list";  * struct "list"],  * struct "list")%ctype
  (fun '((_ as x), (_ as y)) =>
  ((dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )))
  (fun '((_ as x), (_ as y)) retval =>
  ((dlistrep_shape retval 0 )))
  F.
End append.
Module reverse.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun p =>
  ((dlistrep_shape p 0 )))
  (fun p retval =>
  ((dlistrep_shape retval 0 )))
  F.
End reverse.
Module dll_free.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  ((dlistrep_shape x 0 )))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End dll_free.
Module dll_copy.
Definition default : naive_C_Rules.Spec ([ * struct "list"],  * struct "list")%ctype :=
  fun F =>
HoareFun ([ * struct "list"],  * struct "list")%ctype
  (fun x =>
  ((dlistrep_shape x 0 )))
  (fun x retval =>
  ((dlistrep_shape retval 0 )
  **  (dlistrep_shape x 0 )))
  F.
End dll_copy.
Module free_dlist.
Definition default : naive_C_Rules.Spec ([ * struct "list"], void)%ctype :=
  fun F =>
ALL (d: Z),
ALL (n: Z),
ALL (p: Z),
HoareFun ([ * struct "list"], void)%ctype
  (fun x =>
  (((&((x)  # "list" ->ₛ "data")) # Int  |-> d)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> n)
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> p)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_dlist.
Module malloc_dlist.
Definition default : naive_C_Rules.Spec ([i32],  * struct "list")%ctype :=
  fun F =>
ALL (data0: Z),
HoareFun ([i32],  * struct "list")%ctype
  (fun data =>
  (“ (data = data0) ”
  &&  emp))
  (fun data retval =>
  (EX (retval_next: Z)  (retval_prev: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> data0)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> retval_prev)))
  F.
End malloc_dlist.
End Specs.

Module FnPtrSpec.
Module multi_rev.
Definition default : Assertion :=
  func_ptr_spec ( &( "multi_rev" ) ) Specs.multi_rev.default.
End multi_rev.
Module multi_merge.
Definition default : Assertion :=
  func_ptr_spec ( &( "multi_merge" ) ) Specs.multi_merge.default.
End multi_merge.
Module merge.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge" ) ) Specs.merge.default.
End merge.
Module iter_back_2.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter_back_2" ) ) Specs.iter_back_2.default.
End iter_back_2.
Module iter_back.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter_back" ) ) Specs.iter_back.default.
End iter_back.
Module iter.
Definition default : Assertion :=
  func_ptr_spec ( &( "iter" ) ) Specs.iter.default.
End iter.
Module append.
Definition default : Assertion :=
  func_ptr_spec ( &( "append" ) ) Specs.append.default.
End append.
Module reverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "reverse" ) ) Specs.reverse.default.
End reverse.
Module dll_free.
Definition default : Assertion :=
  func_ptr_spec ( &( "dll_free" ) ) Specs.dll_free.default.
End dll_free.
Module dll_copy.
Definition default : Assertion :=
  func_ptr_spec ( &( "dll_copy" ) ) Specs.dll_copy.default.
End dll_copy.
Module free_dlist.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_dlist" ) ) Specs.free_dlist.default.
End free_dlist.
Module malloc_dlist.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_dlist" ) ) Specs.malloc_dlist.default.
End malloc_dlist.
End FnPtrSpec.

(*----- Function dll_copy -----*)

Definition dll_copy_safety_wit_1 :=
forall (x: Z) ,
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (dlistrep_shape x 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dll_copy_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x = 0)),
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (dlistrep_shape x 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dll_copy_entail_wit_1 :=
forall (x: Z) (x_2: Z) (y: Z) (retval: Z) (retval_next: Z) (retval_prev: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval_next = 0)) (PreH3 : (retval_prev = 0)) (PreH4 : (x <> 0)),
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> retval_prev)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
|--
  EX (p_prev: Z)  (v: Z)  (t_next: Z)  (t_prev: Z) ,
  “ (retval <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev y )
  **  (dlistrep_shape y p_prev )
  **  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape retval 0 t_prev retval )
.

Definition dll_copy_entail_wit_2 :=
forall (x: Z) (retval: Z) (retval_next: Z) (retval_prev: Z) (p_prev: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (t_prev: Z) (y: Z) (x_2: Z) (y_2: Z) (retval_2: Z) (retval_next_2: Z) (retval_prev_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_next_2 = 0)) (PreH3 : (retval_prev_2 = 0)) (PreH4 : (t <> 0)) (PreH5 : (t_next = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_next = 0)) (PreH8 : (retval_prev = 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)),
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next_2)
  **  ((&((retval_2)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y_2 p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
|--
  EX (p_prev_2: Z)  (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (retval_2 <> 0) ”
  &&  “ (t_next_2 = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  (dllseg_shape x 0 p_prev_2 y_2 )
  **  (dlistrep_shape y_2 p_prev_2 )
  **  ((&((retval_2)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape y 0 t_prev_2 retval_2 )
.

Definition dll_copy_return_wit_1 :=
forall (x: Z) (retval: Z) (retval_next: Z) (retval_prev: Z) (p_prev: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (t_prev: Z) (y: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_prev = 0)) (PreH6 : (x <> 0)) (PreH7 : (p = 0)),
  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  (dlistrep_shape p p_prev )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
|--
  (dlistrep_shape y 0 )
  **  (dlistrep_shape x 0 )
.

Definition dll_copy_return_wit_2 :=
forall (x: Z)  (PreH1 : (x = 0)),
  (dlistrep_shape x 0 )
|--
  (dlistrep_shape 0 0 )
  **  (dlistrep_shape x 0 )
.

Definition dll_copy_partial_solve_wit_1 :=
forall (x: Z)  (PreH1 : (x <> 0)),
  (dlistrep_shape x 0 )
|--
  EX (x_2: Z)  (y: Z) ,
  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
.

Definition dll_copy_partial_solve_wit_2 :=
forall (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
|--
  “ (x_2 = x_2) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
.

Definition dll_copy_partial_solve_wit_3 :=
forall (x: Z) (retval: Z) (retval_next: Z) (retval_prev: Z) (p_prev: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (t_prev: Z) (y: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_prev = 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)),
  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  (dlistrep_shape p p_prev )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (t <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y_2 p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
.

Definition dll_copy_partial_solve_wit_4 :=
forall (x: Z) (retval: Z) (retval_next: Z) (retval_prev: Z) (p_prev: Z) (v: Z) (t: Z) (t_next: Z) (p: Z) (t_prev: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (t_next = 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval_next = 0)) (PreH5 : (retval_prev = 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)),
  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y_2 p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
|--
  “ (x_2 = x_2) ”
  &&  “ (t <> 0) ”
  &&  “ (t_next = 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_next = 0) ”
  &&  “ (retval_prev = 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y_2 p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  (dllseg_shape x 0 p_prev p )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape y 0 t_prev t )
.

(*----- Function dll_free -----*)

Definition dll_free_entail_wit_1 :=
forall (x: Z) ,
  (dlistrep_shape x 0 )
|--
  EX (prev: Z) ,
  (dlistrep_shape x prev )
.

Definition dll_free_entail_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (dlistrep_shape y x )
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  EX (prev: Z) ,
  (dlistrep_shape y prev )
  **  ((( &( "y" ) )) # Ptr  |->_)
.

Definition dll_free_return_wit_1 :=
forall (prev: Z) (x: Z)  (PreH1 : (x = 0)),
  (dlistrep_shape x prev )
|--
  TT && emp 
.

Definition dll_free_partial_solve_wit_1 :=
forall (prev: Z) (x: Z)  (PreH1 : (x <> 0)),
  (dlistrep_shape x prev )
|--
  EX (x_2: Z)  (y: Z) ,
  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> prev)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
.

Definition dll_free_partial_solve_wit_2 :=
forall (prev: Z) (x: Z) (x_2: Z) (y: Z)  (PreH1 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> prev)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
|--
  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> prev)
  **  (dlistrep_shape y x )
.

(*----- Function reverse -----*)

Definition reverse_safety_wit_1 :=
forall (p: Z) ,
  ((( &( "v" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (dlistrep_shape p 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition reverse_entail_wit_1 :=
forall (p: Z) ,
  (dlistrep_shape p 0 )
|--
  (dlistrep_shape 0 p )
  **  (dlistrep_shape p 0 )
.

Definition reverse_entail_wit_2 :=
forall (v: Z) (w: Z) (x: Z) (y: Z)  (PreH1 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (dlistrep_shape y v )
  **  ((&((v)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dlistrep_shape w v )
  **  ((( &( "t" ) )) # Ptr  |-> y)
|--
  (dlistrep_shape v y )
  **  (dlistrep_shape y v )
  **  ((( &( "t" ) )) # Ptr  |->_)
.

Definition reverse_return_wit_1 :=
forall (v: Z) (w: Z)  (PreH1 : (v = 0)),
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
|--
  (dlistrep_shape w 0 )
.

Definition reverse_partial_solve_wit_1 :=
forall (v: Z) (w: Z)  (PreH1 : (v <> 0)),
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
|--
  EX (x: Z)  (y: Z) ,
  “ (v <> 0) ”
  &&  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y v )
  **  ((&((v)  # "list" ->ₛ "prev")) # Ptr  |-> w)
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dlistrep_shape w v )
.

(*----- Function append -----*)

Definition append_safety_wit_1 :=
forall (x: Z) (y: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition append_entail_wit_1 :=
forall (x: Z) (y: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y 0 )
|--
  EX (v: Z)  (t_next: Z)  (t_prev: Z) ,
  “ (y_2 = t_next) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev x )
  **  (dlistrep_shape y 0 )
.

Definition append_entail_wit_2 :=
forall (x: Z) (y: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z) (x_2: Z) (y_2: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)),
  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  (dlistrep_shape y 0 )
|--
  EX (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (y_2 = t_next_2) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (dlistrep_shape y_2 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape x 0 t_prev_2 u )
  **  (dlistrep_shape y 0 )
.

Definition append_return_wit_1 :=
forall (x: Z) (y: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z) (x_2: Z) (y_2: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (y <> 0)),
  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition append_return_wit_2 :=
forall (x: Z) (y: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (y = 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  (dlistrep_shape y 0 )
|--
  (dlistrep_shape x 0 )
.

Definition append_return_wit_3 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 0)),
  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
|--
  (dlistrep_shape y 0 )
.

Definition append_partial_solve_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)),
  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y 0 )
.

Definition append_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  (dlistrep_shape y 0 )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  (dlistrep_shape y 0 )
.

Definition append_partial_solve_wit_3 :=
forall (x: Z) (y: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (y <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  (dlistrep_shape y 0 )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u = 0) ”
  &&  “ (y <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

(*----- Function iter -----*)

Definition iter_entail_wit_1 :=
forall (l: Z) ,
  (dlistrep_shape l 0 )
|--
  EX (p_prev: Z) ,
  (dllseg_shape l 0 p_prev l )
  **  (dlistrep_shape l p_prev )
.

Definition iter_entail_wit_2 :=
forall (l: Z) (p_prev: Z) (p: Z) (x: Z) (y: Z)  (PreH1 : (p <> 0)),
  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg_shape l 0 p_prev p )
|--
  EX (p_prev_2: Z) ,
  (dllseg_shape l 0 p_prev_2 y )
  **  (dlistrep_shape y p_prev_2 )
.

Definition iter_return_wit_1 :=
forall (l: Z) (p_prev: Z) (p: Z)  (PreH1 : (p = 0)),
  (dllseg_shape l 0 p_prev p )
  **  (dlistrep_shape p p_prev )
|--
  (dlistrep_shape l 0 )
.

Definition iter_partial_solve_wit_1 :=
forall (l: Z) (p_prev: Z) (p: Z)  (PreH1 : (p <> 0)),
  (dllseg_shape l 0 p_prev p )
  **  (dlistrep_shape p p_prev )
|--
  EX (x: Z)  (y: Z) ,
  “ (p <> 0) ”
  &&  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y p )
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  ((&((p)  # "list" ->ₛ "data")) # Int  |-> x)
  **  (dllseg_shape l 0 p_prev p )
.

(*----- Function iter_back -----*)

Definition iter_back_safety_wit_1 :=
forall (l_prev: Z) (l: Z) (head: Z)  (PreH1 : (head <> 0)),
  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  (dllseg_shape head 0 l_prev l )
  **  (dlistrep_shape l l_prev )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition iter_back_entail_wit_1 :=
forall (l_prev: Z) (l: Z) (head: Z)  (PreH1 : (l <> 0)) (PreH2 : (head <> 0)),
  (dllseg_shape head 0 l_prev l )
  **  (dlistrep_shape l l_prev )
|--
  EX (v: Z)  (p_prev: Z)  (p_next: Z) ,
  “ (l <> 0) ”
  &&  “ (l <> 0) ”
  &&  “ (head <> 0) ”
  &&  ((&((l)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((l)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head 0 p_prev l )
  **  ((&((l)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next l )
.

Definition iter_back_entail_wit_2 :=
forall (l: Z) (head: Z) (v: Z) (p: Z) (p_prev: Z) (p_next: Z)  (PreH1 : (p <> head)) (PreH2 : (p <> 0)) (PreH3 : (l <> 0)) (PreH4 : (head <> 0)),
  ((&((p)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head 0 p_prev p )
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next p )
|--
  EX (v_2: Z)  (p_prev_2: Z)  (p_next_2: Z) ,
  “ (p_prev <> 0) ”
  &&  “ (l <> 0) ”
  &&  “ (head <> 0) ”
  &&  ((&((p_prev)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((p_prev)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev_2)
  **  (dllseg_shape head 0 p_prev_2 p_prev )
  **  ((&((p_prev)  # "list" ->ₛ "next")) # Ptr  |-> p_next_2)
  **  (dlistrep_shape p_next_2 p_prev )
.

Definition iter_back_return_wit_1 :=
forall (l: Z) (head: Z) (v: Z) (p: Z) (p_prev: Z) (p_next: Z)  (PreH1 : (p = head)) (PreH2 : (p <> 0)) (PreH3 : (l <> 0)) (PreH4 : (head <> 0)),
  ((&((p)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head 0 p_prev p )
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next p )
|--
  (dlistrep_shape p 0 )
.

Definition iter_back_return_wit_2 :=
forall (l_prev: Z) (l: Z) (head: Z)  (PreH1 : (l = 0)) (PreH2 : (head <> 0)),
  (dllseg_shape head 0 l_prev l )
  **  (dlistrep_shape l l_prev )
|--
  (dlistrep_shape head 0 )
.

(*----- Function iter_back_2 -----*)

Definition iter_back_2_entail_wit_1 :=
forall (head_node: Z) (tail_node: Z) (tail_prev: Z) (head: Z) (tail: Z)  (PreH1 : (head_node <> tail_node)) (PreH2 : (head_node <> 0)) (PreH3 : (tail_node <> 0)),
  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dllseg_shape head_node 0 tail_prev tail_node )
  **  (dlistrep_shape tail_node tail_prev )
|--
  EX (v: Z)  (p_prev: Z)  (p_next: Z) ,
  “ (tail_node <> 0) ”
  &&  “ (head_node <> tail_node) ”
  &&  “ (head_node <> 0) ”
  &&  “ (tail_node <> 0) ”
  &&  ((&((tail_node)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((tail_node)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head_node 0 p_prev tail_node )
  **  ((&((tail_node)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next tail_node )
  **  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
.

Definition iter_back_2_entail_wit_2 :=
forall (head_node: Z) (tail_node: Z) (head: Z) (tail: Z) (v: Z) (p: Z) (p_prev: Z) (p_next: Z)  (PreH1 : (p <> head_node)) (PreH2 : (p <> 0)) (PreH3 : (head_node <> tail_node)) (PreH4 : (head_node <> 0)) (PreH5 : (tail_node <> 0)),
  ((&((p)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head_node 0 p_prev p )
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next p )
  **  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
|--
  EX (v_2: Z)  (p_prev_2: Z)  (p_next_2: Z) ,
  “ (p_prev <> 0) ”
  &&  “ (head_node <> tail_node) ”
  &&  “ (head_node <> 0) ”
  &&  “ (tail_node <> 0) ”
  &&  ((&((p_prev)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((p_prev)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev_2)
  **  (dllseg_shape head_node 0 p_prev_2 p_prev )
  **  ((&((p_prev)  # "list" ->ₛ "next")) # Ptr  |-> p_next_2)
  **  (dlistrep_shape p_next_2 p_prev )
  **  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
.

Definition iter_back_2_return_wit_1 :=
forall (head_node: Z) (tail_node: Z) (head: Z) (tail: Z) (v: Z) (p: Z) (p_prev: Z) (p_next: Z)  (PreH1 : (p = head_node)) (PreH2 : (p <> 0)) (PreH3 : (head_node <> tail_node)) (PreH4 : (head_node <> 0)) (PreH5 : (tail_node <> 0)),
  ((&((p)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((p)  # "list" ->ₛ "prev")) # Ptr  |-> p_prev)
  **  (dllseg_shape head_node 0 p_prev p )
  **  ((&((p)  # "list" ->ₛ "next")) # Ptr  |-> p_next)
  **  (dlistrep_shape p_next p )
  **  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
|--
  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dlistrep_shape p 0 )
.

Definition iter_back_2_return_wit_2 :=
forall (head_node: Z) (tail_node: Z) (tail_prev: Z) (head: Z) (tail: Z)  (PreH1 : (head_node = tail_node)) (PreH2 : (head_node <> 0)) (PreH3 : (tail_node <> 0)),
  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dllseg_shape head_node 0 tail_prev tail_node )
  **  (dlistrep_shape tail_node tail_prev )
|--
  ((head) # Ptr  |-> head_node)
  **  ((tail) # Ptr  |-> tail_node)
  **  (dlistrep_shape tail_node 0 )
.

(*----- Function multi_merge -----*)

Definition multi_merge_safety_wit_1 :=
forall (x: Z) (y: Z) (z: Z) ,
  ((( &( "u" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_merge_safety_wit_2 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)),
  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "t" ) )) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> z)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_merge_safety_wit_3 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z) (x_5: Z) (y_5: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_5 <> 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_5 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "t" ) )) # Ptr  |-> z)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> y_5)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_merge_safety_wit_4 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_4 <> 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_4 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((( &( "t" ) )) # Ptr  |-> z)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((( &( "y" ) )) # Ptr  |-> y_2)
  **  ((( &( "z" ) )) # Ptr  |-> y_4)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_merge_entail_wit_1 :=
forall (x: Z) (y: Z) (z: Z) (x_2: Z) (y_2: Z)  (PreH1 : (x <> 0)),
  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
|--
  EX (v: Z)  (t_next: Z)  (t_prev: Z) ,
  “ (y_2 = t_next) ”
  &&  “ (x <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev x )
.

Definition multi_merge_entail_wit_2_1 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z) (x_5: Z) (y_5: Z) (x_6: Z) (y_6: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_5 <> 0)),
  ((&((y_5)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_6 y_5 )
  **  ((&((y_5)  # "list" ->ₛ "next")) # Ptr  |-> y_6)
  **  ((&((y_5)  # "list" ->ₛ "data")) # Int  |-> x_6)
  **  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> u)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (y_3 = t_next_2) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (dlistrep_shape y_2 0 )
  **  (dlistrep_shape y_5 0 )
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape x 0 t_prev_2 u )
.

Definition multi_merge_entail_wit_2_2 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z) (x_5: Z) (y_5: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_4 <> 0)),
  ((&((y_4)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_5 y_4 )
  **  ((&((y_4)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((y_4)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> u)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (y_3 = t_next_2) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (dlistrep_shape y_2 0 )
  **  (dlistrep_shape y_4 0 )
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape x 0 t_prev_2 u )
.

Definition multi_merge_entail_wit_2_3 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z) (x_5: Z) (y_5: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_5 = 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_5 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> u)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (y_3 = t_next_2) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (dlistrep_shape y_2 0 )
  **  (dlistrep_shape y_5 0 )
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape x 0 t_prev_2 u )
.

Definition multi_merge_entail_wit_2_4 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_4 = 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_4 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> u)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (v_2: Z)  (t_next_2: Z)  (t_prev_2: Z) ,
  “ (y_3 = t_next_2) ”
  &&  “ (u <> 0) ”
  &&  “ (x <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "data")) # Int  |-> v_2)
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> t_next_2)
  **  (dlistrep_shape y_2 0 )
  **  (dlistrep_shape y_4 0 )
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev_2)
  **  (dllseg_shape x 0 t_prev_2 u )
.

Definition multi_merge_return_wit_1 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z) (retval: Z) (x_2: Z) (y: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (retval <> 0)),
  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y retval )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition multi_merge_return_wit_2 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z) (retval: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (retval = 0)),
  (dlistrep_shape retval 0 )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition multi_merge_return_wit_3 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (retval: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z = 0)),
  (dlistrep_shape retval y )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition multi_merge_return_wit_4 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (retval: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z = 0)),
  (dlistrep_shape retval y )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition multi_merge_return_wit_5 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (t_prev: Z) (retval: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y = 0)),
  (dlistrep_shape retval t )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  (dlistrep_shape x 0 )
.

Definition multi_merge_return_wit_6 :=
forall (x: Z) (retval: Z)  (PreH1 : (x = 0)),
  (dlistrep_shape retval 0 )
|--
  (dlistrep_shape retval 0 )
.

Definition multi_merge_partial_solve_wit_1 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x = 0)),
  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
|--
  “ (x = 0) ”
  &&  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
.

Definition multi_merge_partial_solve_wit_2 :=
forall (x: Z) (y: Z) (z: Z)  (PreH1 : (x <> 0)),
  (dlistrep_shape x 0 )
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (x <> 0) ”
  &&  ((&((x)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 x )
  **  ((&((x)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  ((&((x)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
.

Definition multi_merge_partial_solve_wit_3 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_4 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)),
  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_3: Z)  (y_3: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_5 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)),
  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_4: Z)  (y_4: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_6 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y = 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y = 0) ”
  &&  (dlistrep_shape u t )
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_7 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z <> 0)),
  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_5: Z)  (y_5: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (z <> 0) ”
  &&  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_5 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_8 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z <> 0)),
  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_4: Z)  (y_4: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ (z <> 0) ”
  &&  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_4 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_9 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z) (x_5: Z) (y_5: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z <> 0)) (PreH8 : (y_5 <> 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_5 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_6: Z)  (y_6: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_5 <> 0) ”
  &&  ((&((y_5)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_6 y_5 )
  **  ((&((y_5)  # "list" ->ₛ "next")) # Ptr  |-> y_6)
  **  ((&((y_5)  # "list" ->ₛ "data")) # Int  |-> x_6)
  **  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_10 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z <> 0)) (PreH8 : (y_4 <> 0)),
  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_4 z )
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_5: Z)  (y_5: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ (z <> 0) ”
  &&  “ (y_4 <> 0) ”
  &&  ((&((y_4)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y_5 y_4 )
  **  ((&((y_4)  # "list" ->ₛ "next")) # Ptr  |-> y_5)
  **  ((&((y_4)  # "list" ->ₛ "data")) # Int  |-> x_5)
  **  ((&((z)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  ((&((z)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((z)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> z)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> z)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_11 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z) (x_4: Z) (y_4: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 <> 0)) (PreH7 : (z = 0)),
  ((&((y_2)  # "list" ->ₛ "prev")) # Ptr  |-> 0)
  **  (dlistrep_shape y_4 y_2 )
  **  ((&((y_2)  # "list" ->ₛ "next")) # Ptr  |-> y_4)
  **  ((&((y_2)  # "list" ->ₛ "data")) # Int  |-> x_4)
  **  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 <> 0) ”
  &&  “ (z = 0) ”
  &&  (dlistrep_shape u y )
  **  (dlistrep_shape y_2 0 )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_12 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z) (x_2: Z) (y_2: Z) (x_3: Z) (y_3: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u <> 0)) (PreH5 : (y <> 0)) (PreH6 : (y_2 = 0)) (PreH7 : (z = 0)),
  ((&((u)  # "list" ->ₛ "prev")) # Ptr  |-> y)
  **  (dlistrep_shape y_3 u )
  **  ((&((u)  # "list" ->ₛ "next")) # Ptr  |-> y_3)
  **  ((&((u)  # "list" ->ₛ "data")) # Int  |-> x_3)
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (y_2 = 0) ”
  &&  “ (z = 0) ”
  &&  (dlistrep_shape u y )
  **  (dlistrep_shape y_2 0 )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> t)
  **  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_13 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (y: Z) (z: Z) (t_prev: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)),
  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
  **  (dlistrep_shape u t )
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u = 0) ”
  &&  (dlistrep_shape y 0 )
  **  (dlistrep_shape z 0 )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> t_next)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

Definition multi_merge_partial_solve_wit_14 :=
forall (x: Z) (v: Z) (t: Z) (u: Z) (t_next: Z) (t_prev: Z) (retval: Z)  (PreH1 : (u = t_next)) (PreH2 : (t <> 0)) (PreH3 : (x <> 0)) (PreH4 : (u = 0)) (PreH5 : (retval <> 0)),
  (dlistrep_shape retval 0 )
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
|--
  EX (x_2: Z)  (y: Z) ,
  “ (u = t_next) ”
  &&  “ (t <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (u = 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "list" ->ₛ "prev")) # Ptr  |->_)
  **  (dlistrep_shape y retval )
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> y)
  **  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  ((&((t)  # "list" ->ₛ "data")) # Int  |-> v)
  **  ((&((t)  # "list" ->ₛ "next")) # Ptr  |-> retval)
  **  ((&((t)  # "list" ->ₛ "prev")) # Ptr  |-> t_prev)
  **  (dllseg_shape x 0 t_prev t )
.

(*----- Function multi_rev -----*)

Definition multi_rev_safety_wit_1 :=
forall (p: Z) (q: Z) ,
  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "w" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (dlistrep_shape p 0 )
  **  (dlistrep_shape q 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_rev_safety_wit_2 :=
forall (p: Z) (q: Z) ,
  ((( &( "y" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Ptr  |->_)
  **  ((( &( "v" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> 0)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  (dlistrep_shape p 0 )
  **  (dlistrep_shape q 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition multi_rev_safety_wit_3 :=
forall (p: Z) (q: Z) (v: Z) (w: Z) (y: Z) (x: Z) ,
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
  **  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "q" ) )) # Ptr  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition multi_rev_entail_wit_1 :=
forall (p: Z) (q: Z) ,
  (dlistrep_shape p 0 )
  **  (dlistrep_shape q 0 )
|--
  (dlistrep_shape 0 p )
  **  (dlistrep_shape p 0 )
  **  (dlistrep_shape 0 q )
  **  (dlistrep_shape q 0 )
.

Definition multi_rev_entail_wit_2_1 :=
forall (v: Z) (w: Z) (y: Z) (x: Z) (x_2: Z) (y_2: Z)  (PreH1 : (v <> 0)),
  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> w)
  **  (dlistrep_shape y_2 v )
  **  ((&((v)  # "list" ->ₛ "prev")) # Ptr  |-> y_2)
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape w v )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
  **  ((( &( "t" ) )) # Ptr  |-> y_2)
|--
  (dlistrep_shape v y_2 )
  **  (dlistrep_shape y_2 v )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
  **  ((( &( "t" ) )) # Ptr  |->_)
.

Definition multi_rev_entail_wit_2_2 :=
forall (v: Z) (w: Z) (y: Z) (x: Z) (x_2: Z) (y_2: Z)  (PreH1 : (v = 0)) (PreH2 : (y <> 0)),
  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> x)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> y_2)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape w v )
  **  (dlistrep_shape x y )
  **  ((( &( "t" ) )) # Ptr  |-> y_2)
|--
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
  **  (dlistrep_shape y y_2 )
  **  (dlistrep_shape y_2 y )
  **  ((( &( "t" ) )) # Ptr  |->_)
.

Definition multi_rev_return_wit_1 :=
forall (v: Z) (y: Z) (retval: Z)  (PreH1 : (v = 0)) (PreH2 : (y = 0)),
  (dlistrep_shape retval 0 )
|--
  (dlistrep_shape retval 0 )
.

Definition multi_rev_partial_solve_wit_1 :=
forall (v: Z) (w: Z) (y: Z) (x: Z)  (PreH1 : (v <> 0)),
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (v <> 0) ”
  &&  ((&((v)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 v )
  **  ((&((v)  # "list" ->ₛ "prev")) # Ptr  |-> w)
  **  ((&((v)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape w v )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
.

Definition multi_rev_partial_solve_wit_2 :=
forall (v: Z) (w: Z) (y: Z) (x: Z)  (PreH1 : (v = 0)) (PreH2 : (y <> 0)),
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
|--
  EX (x_2: Z)  (y_2: Z) ,
  “ (v = 0) ”
  &&  “ (y <> 0) ”
  &&  ((&((y)  # "list" ->ₛ "next")) # Ptr  |-> y_2)
  **  (dlistrep_shape y_2 y )
  **  ((&((y)  # "list" ->ₛ "prev")) # Ptr  |-> x)
  **  ((&((y)  # "list" ->ₛ "data")) # Int  |-> x_2)
  **  (dlistrep_shape w v )
  **  (dlistrep_shape x y )
.

Definition multi_rev_partial_solve_wit_3 :=
forall (v: Z) (w: Z) (y: Z) (x: Z)  (PreH1 : (v = 0)) (PreH2 : (y = 0)),
  (dlistrep_shape w v )
  **  (dlistrep_shape v w )
  **  (dlistrep_shape x y )
  **  (dlistrep_shape y x )
|--
  “ (v = 0) ”
  &&  “ (y = 0) ”
  &&  (dlistrep_shape w 0 )
  **  (dlistrep_shape x 0 )
.

Module Type VC_Correct.

Include dll_shape_Strategy_Correct.

Axiom proof_of_dll_copy_safety_wit_1 : dll_copy_safety_wit_1.
Axiom proof_of_dll_copy_safety_wit_2 : dll_copy_safety_wit_2.
Axiom proof_of_dll_copy_entail_wit_1 : dll_copy_entail_wit_1.
Axiom proof_of_dll_copy_entail_wit_2 : dll_copy_entail_wit_2.
Axiom proof_of_dll_copy_return_wit_1 : dll_copy_return_wit_1.
Axiom proof_of_dll_copy_return_wit_2 : dll_copy_return_wit_2.
Axiom proof_of_dll_copy_partial_solve_wit_1 : dll_copy_partial_solve_wit_1.
Axiom proof_of_dll_copy_partial_solve_wit_2 : dll_copy_partial_solve_wit_2.
Axiom proof_of_dll_copy_partial_solve_wit_3 : dll_copy_partial_solve_wit_3.
Axiom proof_of_dll_copy_partial_solve_wit_4 : dll_copy_partial_solve_wit_4.
Axiom proof_of_dll_free_entail_wit_1 : dll_free_entail_wit_1.
Axiom proof_of_dll_free_entail_wit_2 : dll_free_entail_wit_2.
Axiom proof_of_dll_free_return_wit_1 : dll_free_return_wit_1.
Axiom proof_of_dll_free_partial_solve_wit_1 : dll_free_partial_solve_wit_1.
Axiom proof_of_dll_free_partial_solve_wit_2 : dll_free_partial_solve_wit_2.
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
Axiom proof_of_append_return_wit_3 : append_return_wit_3.
Axiom proof_of_append_partial_solve_wit_1 : append_partial_solve_wit_1.
Axiom proof_of_append_partial_solve_wit_2 : append_partial_solve_wit_2.
Axiom proof_of_append_partial_solve_wit_3 : append_partial_solve_wit_3.
Axiom proof_of_iter_entail_wit_1 : iter_entail_wit_1.
Axiom proof_of_iter_entail_wit_2 : iter_entail_wit_2.
Axiom proof_of_iter_return_wit_1 : iter_return_wit_1.
Axiom proof_of_iter_partial_solve_wit_1 : iter_partial_solve_wit_1.
Axiom proof_of_iter_back_safety_wit_1 : iter_back_safety_wit_1.
Axiom proof_of_iter_back_entail_wit_1 : iter_back_entail_wit_1.
Axiom proof_of_iter_back_entail_wit_2 : iter_back_entail_wit_2.
Axiom proof_of_iter_back_return_wit_1 : iter_back_return_wit_1.
Axiom proof_of_iter_back_return_wit_2 : iter_back_return_wit_2.
Axiom proof_of_iter_back_2_entail_wit_1 : iter_back_2_entail_wit_1.
Axiom proof_of_iter_back_2_entail_wit_2 : iter_back_2_entail_wit_2.
Axiom proof_of_iter_back_2_return_wit_1 : iter_back_2_return_wit_1.
Axiom proof_of_iter_back_2_return_wit_2 : iter_back_2_return_wit_2.
Axiom proof_of_multi_merge_safety_wit_1 : multi_merge_safety_wit_1.
Axiom proof_of_multi_merge_safety_wit_2 : multi_merge_safety_wit_2.
Axiom proof_of_multi_merge_safety_wit_3 : multi_merge_safety_wit_3.
Axiom proof_of_multi_merge_safety_wit_4 : multi_merge_safety_wit_4.
Axiom proof_of_multi_merge_entail_wit_1 : multi_merge_entail_wit_1.
Axiom proof_of_multi_merge_entail_wit_2_1 : multi_merge_entail_wit_2_1.
Axiom proof_of_multi_merge_entail_wit_2_2 : multi_merge_entail_wit_2_2.
Axiom proof_of_multi_merge_entail_wit_2_3 : multi_merge_entail_wit_2_3.
Axiom proof_of_multi_merge_entail_wit_2_4 : multi_merge_entail_wit_2_4.
Axiom proof_of_multi_merge_return_wit_1 : multi_merge_return_wit_1.
Axiom proof_of_multi_merge_return_wit_2 : multi_merge_return_wit_2.
Axiom proof_of_multi_merge_return_wit_3 : multi_merge_return_wit_3.
Axiom proof_of_multi_merge_return_wit_4 : multi_merge_return_wit_4.
Axiom proof_of_multi_merge_return_wit_5 : multi_merge_return_wit_5.
Axiom proof_of_multi_merge_return_wit_6 : multi_merge_return_wit_6.
Axiom proof_of_multi_merge_partial_solve_wit_1 : multi_merge_partial_solve_wit_1.
Axiom proof_of_multi_merge_partial_solve_wit_2 : multi_merge_partial_solve_wit_2.
Axiom proof_of_multi_merge_partial_solve_wit_3 : multi_merge_partial_solve_wit_3.
Axiom proof_of_multi_merge_partial_solve_wit_4 : multi_merge_partial_solve_wit_4.
Axiom proof_of_multi_merge_partial_solve_wit_5 : multi_merge_partial_solve_wit_5.
Axiom proof_of_multi_merge_partial_solve_wit_6 : multi_merge_partial_solve_wit_6.
Axiom proof_of_multi_merge_partial_solve_wit_7 : multi_merge_partial_solve_wit_7.
Axiom proof_of_multi_merge_partial_solve_wit_8 : multi_merge_partial_solve_wit_8.
Axiom proof_of_multi_merge_partial_solve_wit_9 : multi_merge_partial_solve_wit_9.
Axiom proof_of_multi_merge_partial_solve_wit_10 : multi_merge_partial_solve_wit_10.
Axiom proof_of_multi_merge_partial_solve_wit_11 : multi_merge_partial_solve_wit_11.
Axiom proof_of_multi_merge_partial_solve_wit_12 : multi_merge_partial_solve_wit_12.
Axiom proof_of_multi_merge_partial_solve_wit_13 : multi_merge_partial_solve_wit_13.
Axiom proof_of_multi_merge_partial_solve_wit_14 : multi_merge_partial_solve_wit_14.
Axiom proof_of_multi_rev_safety_wit_1 : multi_rev_safety_wit_1.
Axiom proof_of_multi_rev_safety_wit_2 : multi_rev_safety_wit_2.
Axiom proof_of_multi_rev_safety_wit_3 : multi_rev_safety_wit_3.
Axiom proof_of_multi_rev_entail_wit_1 : multi_rev_entail_wit_1.
Axiom proof_of_multi_rev_entail_wit_2_1 : multi_rev_entail_wit_2_1.
Axiom proof_of_multi_rev_entail_wit_2_2 : multi_rev_entail_wit_2_2.
Axiom proof_of_multi_rev_return_wit_1 : multi_rev_return_wit_1.
Axiom proof_of_multi_rev_partial_solve_wit_1 : multi_rev_partial_solve_wit_1.
Axiom proof_of_multi_rev_partial_solve_wit_2 : multi_rev_partial_solve_wit_2.
Axiom proof_of_multi_rev_partial_solve_wit_3 : multi_rev_partial_solve_wit_3.

End VC_Correct.
