From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.minisat Require Import vec_qcp_strategy_goal.
From SimpleC.EE.Applications_human.minisat Require Import vec_qcp_strategy_proof.

Module Specs.
Module vecp_remove.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ ((@In Z) e l ) ”
  &&  (Vecp.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (k: Z) ,
  “ ((@first_occurrence Z) e l k ) ”
  &&  (Vecp.rep v ((@remove_nth Z) (k) (l)) )))
  F.
End vecp_remove.
Module vecp_push.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  ((Vecp.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  ((Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End vecp_push.
Module vecp_resize.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  (“ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Vecp.rep_ptr v p ((@sublist Z) (0) (k) (l)) )))
  F.
End vecp_resize.
Module vecp_size.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"], i32)%ctype
  (fun v =>
  ((Vecp.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )))
  F.
End vecp_size.
Module vecp_begin.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"],  *  * void)%ctype
  (fun v =>
  ((Vecp.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = p) ”
  &&  (Vecp.rep_ptr v p l )))
  F.
End vecp_begin.
Module vecp_delete.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((Vecp.rep v l )))
  (fun v (_ : unit) =>
  ((Vecp.shell v )))
  F.
End vecp_delete.
Module vecp_new.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((Vecp.shell v )))
  (fun v (_ : unit) =>
  ((Vecp.rep v (@nil Z) )))
  F.
End vecp_new.
Module veci_push.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  ((Veci.rep v l )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  ((Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End veci_push.
Module vec_next_capacity.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun cap =>
  (“ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  emp))
  (fun cap retval =>
(orp
  (“ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  emp)
  (“ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  emp)))
  F.
End vec_next_capacity.
Module veci_resize.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  (Veci.rep_ptr v p l )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  (“ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Veci.rep_ptr v p ((@sublist Z) (0) (k) (l)) )))
  F.
End veci_resize.
Module veci_size.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"], i32)%ctype
  (fun v =>
  ((Veci.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (Veci.rep_ptr v p l )))
  F.
End veci_size.
Module veci_begin.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype :=
  fun F =>
ALL (p: Z),
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"],  * i32)%ctype
  (fun v =>
  ((Veci.rep_ptr v p l )))
  (fun v retval =>
  (“ (retval = p) ”
  &&  (Veci.rep_ptr v p l )))
  F.
End veci_begin.
Module veci_delete.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((Veci.rep v l )))
  (fun v (_ : unit) =>
  ((Veci.shell v )))
  F.
End veci_delete.
Module veci_new.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((Veci.shell v )))
  (fun v (_ : unit) =>
  ((Veci.rep v (@nil Z) )))
  F.
End veci_new.
Module qcp_qcp_assert.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
HoareFun ([i32], void)%ctype
  (fun expr =>
  (“ (expr <> 0) ”
  &&  emp))
  (fun expr (_ : unit) =>
  (TT && emp ))
  F.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Definition default : naive_C_Rules.Spec ([ *  * void], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (l: (@list Z)),
HoareFun ([ *  * void], void)%ctype
  (fun p =>
  (“ (0 <= size) ”
  &&  “ (size <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  (PtrArray.seg p 0 size l )
  **  (PtrArray.undef_seg p size cap )))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Definition default : naive_C_Rules.Spec ([ *  * void; i32;  * i32],  *  * void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (l: (@list Z)),
ALL (preferred: Z),
HoareFun ([ *  * void; i32;  * i32],  *  * void)%ctype
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) =>
  (“ (0 <= size) ”
  &&  “ (size = old_cap) ”
  &&  “ (old_cap < preferred) ”
  &&  “ ((old_cap = 0) -> (p = 0)) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (PtrArray.seg p 0 size l )))
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) retval =>
(orp
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual) ”
  &&  “ (actual <= preferred) ”
  &&  “ (actual = preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (PtrArray.seg retval 0 size l )
  **  (PtrArray.undef_seg retval size actual ))
  (EX (actual_2: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual_2) ”
  &&  “ (actual_2 <= preferred) ”
  &&  “ (actual_2 = (old_cap + 1 )) ”
  &&  ((new_cap) # Int  |-> actual_2)
  **  (PtrArray.seg retval 0 size l )
  **  (PtrArray.undef_seg retval size actual_2 ))))
  F.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Definition default : naive_C_Rules.Spec ([i32],  *  * void)%ctype :=
  fun F =>
HoareFun ([i32],  *  * void)%ctype
  (fun cap =>
  (“ (cap > 0) ”
  &&  emp))
  (fun cap retval =>
  (“ (retval <> 0) ”
  &&  (PtrArray.undef_full retval cap )))
  F.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun p =>
  (“ (0 <= size) ”
  &&  “ (size <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  (IntArray.seg p 0 size l )
  **  (IntArray.undef_seg p size cap )))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End vec_int_array_free.
Module vec_int_array_realloc.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype :=
  fun F =>
ALL (size: Z),
ALL (l: (@list Z)),
ALL (preferred: Z),
HoareFun ([ * i32; i32;  * i32],  * i32)%ctype
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) =>
  (“ (0 <= size) ”
  &&  “ (size = old_cap) ”
  &&  “ (old_cap < preferred) ”
  &&  “ ((old_cap = 0) -> (p = 0)) ”
  &&  ((new_cap) # Int  |-> preferred)
  **  (IntArray.seg p 0 size l )))
  (fun '((_ as p), ((_ as old_cap), (_ as new_cap))) retval =>
(orp
  (EX (actual: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual) ”
  &&  “ (actual <= preferred) ”
  &&  “ (actual = preferred) ”
  &&  ((new_cap) # Int  |-> actual)
  **  (IntArray.seg retval 0 size l )
  **  (IntArray.undef_seg retval size actual ))
  (EX (actual_2: Z) ,
  “ (retval <> 0) ”
  &&  “ (old_cap < actual_2) ”
  &&  “ (actual_2 <= preferred) ”
  &&  “ (actual_2 = (old_cap + 1 )) ”
  &&  ((new_cap) # Int  |-> actual_2)
  **  (IntArray.seg retval 0 size l )
  **  (IntArray.undef_seg retval size actual_2 ))))
  F.
End vec_int_array_realloc.
Module vec_resource_stop.
Definition default : naive_C_Rules.Spec ([], void)%ctype :=
  fun F =>
HoareFun ([], void)%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ (_ : unit) =>
  (“ (0 = 1) ”
  &&  emp))
  F.
End vec_resource_stop.
End Specs.

Module FnPtrSpec.
Module vecp_remove.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_remove" ) ) Specs.vecp_remove.default.
End vecp_remove.
Module vecp_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_push" ) ) Specs.vecp_push.default.
End vecp_push.
Module vecp_resize.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_resize" ) ) Specs.vecp_resize.default.
End vecp_resize.
Module vecp_size.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_size" ) ) Specs.vecp_size.default.
End vecp_size.
Module vecp_begin.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_begin" ) ) Specs.vecp_begin.default.
End vecp_begin.
Module vecp_delete.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_delete" ) ) Specs.vecp_delete.default.
End vecp_delete.
Module vecp_new.
Definition default : Assertion :=
  func_ptr_spec ( &( "vecp_new" ) ) Specs.vecp_new.default.
End vecp_new.
Module veci_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_push" ) ) Specs.veci_push.default.
End veci_push.
Module vec_next_capacity.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_next_capacity" ) ) Specs.vec_next_capacity.default.
End vec_next_capacity.
Module veci_resize.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_resize" ) ) Specs.veci_resize.default.
End veci_resize.
Module veci_size.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_size" ) ) Specs.veci_size.default.
End veci_size.
Module veci_begin.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_begin" ) ) Specs.veci_begin.default.
End veci_begin.
Module veci_delete.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_delete" ) ) Specs.veci_delete.default.
End veci_delete.
Module veci_new.
Definition default : Assertion :=
  func_ptr_spec ( &( "veci_new" ) ) Specs.veci_new.default.
End veci_new.
Module qcp_qcp_assert.
Definition default : Assertion :=
  func_ptr_spec ( &( "qcp_assert" ) ) Specs.qcp_qcp_assert.default.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_free" ) ) Specs.vec_ptr_array_free.default.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_realloc" ) ) Specs.vec_ptr_array_realloc.default.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_ptr_array_alloc" ) ) Specs.vec_ptr_array_alloc.default.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_int_array_free" ) ) Specs.vec_int_array_free.default.
End vec_int_array_free.
Module vec_int_array_realloc.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_int_array_realloc" ) ) Specs.vec_int_array_realloc.default.
End vec_int_array_realloc.
Module vec_resource_stop.
Definition default : Assertion :=
  func_ptr_spec ( &( "vec_resource_stop" ) ) Specs.vec_resource_stop.default.
End vec_resource_stop.
End FnPtrSpec.

(*----- Function veci_new -----*)

Definition veci_new_safety_wit_1 :=
forall (v: Z) ,
  ((( &( "v" ) )) # Ptr  |-> v)
  **  (Veci.shell v )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition veci_new_safety_wit_2 :=
forall (v: Z) ,
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition veci_new_safety_wit_3 :=
forall (v: Z) ,
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 0)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition veci_new_return_wit_1 :=
(
forall (v: Z) ,
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 0)
|--
  (Veci.rep v (@nil Z) )
) \/
(
  TT && emp 
|--
  “ (0 <= ((@Zlength Z) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) <= 0) ”
  &&  “ (vec_buf_ok 0 0 ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  (IntArray.undef_seg 0 ((@Zlength Z) ((@nil Z))) 0 )
  **  (IntArray.seg 0 0 ((@Zlength Z) ((@nil Z))) (@nil Z) )
).

Definition veci_new_return_wit_1_split_goal_1 :=
  (0 <= ((@Zlength Z) ((@nil Z))))
.

Definition veci_new_return_wit_1_split_goal_2 :=
  (((@Zlength Z) ((@nil Z))) <= 0)
.

Definition veci_new_return_wit_1_split_goal_3 :=
  (vec_buf_ok 0 0 )
.

Definition veci_new_return_wit_1_split_goal_4 :=
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition veci_new_return_wit_1_split_goal_spatial :=
  TT && emp 
|--
  (IntArray.undef_seg 0 ((@Zlength Z) ((@nil Z))) 0 )
  **  (IntArray.seg 0 0 ((@Zlength Z) ((@nil Z))) (@nil Z) )
.

Definition veci_new_partial_solve_wit_1 :=
forall (v: Z) ,
  (Veci.shell v )
|--
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |->_)
.

(*----- Function veci_delete -----*)

Definition veci_delete_return_wit_1 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  (Veci.shell v )
.

Definition veci_delete_partial_solve_wit_1 :=
forall (l: (@list Z)) (v: Z) ,
  (Veci.rep v l )
|--
  EX (p: Z)  (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

Definition veci_delete_partial_solve_wit_2_pure :=
(
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
) \/
(
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (vec_buf_ok cap p )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
).

Definition veci_delete_partial_solve_wit_2_pure_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (vec_buf_ok cap p )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
.

Definition veci_delete_partial_solve_wit_2_aux :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

Definition veci_delete_partial_solve_wit_2 := veci_delete_partial_solve_wit_2_pure -> veci_delete_partial_solve_wit_2_aux.

(*----- Function veci_begin -----*)

Definition veci_begin_return_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  “ (p = p) ”
  &&  (Veci.rep_ptr v p l )
.

Definition veci_begin_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) ,
  (Veci.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

(*----- Function veci_size -----*)

Definition veci_size_return_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (((@Zlength Z) (l)) = ((@Zlength Z) (l))) ”
  &&  (Veci.rep_ptr v p l )
.

Definition veci_size_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) ,
  (Veci.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

(*----- Function veci_resize -----*)

Definition veci_resize_return_wit_1 :=
(
forall (p: Z) (l: (@list Z)) (v: Z) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Veci.rep_ptr v p ((@sublist Z) (0) (k) (l)) )
) \/
(
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  “ (0 <= ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) <= cap) ”
  &&  “ (k = ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
  &&  (IntArray.undef_seg p ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) ((@sublist Z) (0) (k) (l)) )
).

Definition veci_resize_return_wit_1_split_goal_1 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
.

Definition veci_resize_return_wit_1_split_goal_2 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (0 <= ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
.

Definition veci_resize_return_wit_1_split_goal_3 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) <= cap) ”
.

Definition veci_resize_return_wit_1_split_goal_4 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (k = ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
.

Definition veci_resize_return_wit_1_split_goal_spatial :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  (IntArray.undef_seg p ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) ((@sublist Z) (0) (k) (l)) )
.

Definition veci_resize_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= ((@Zlength Z) (l)))),
  (Veci.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |->_)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

(*----- Function vec_next_capacity -----*)

Definition vec_next_capacity_safety_wit_1 :=
forall (cap: Z)  (PreH1 : (0 <= cap)) (PreH2 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (INT_MAX <= INT_MAX) ”
  &&  “ ((INT_MIN) <= INT_MAX) ”
.

Definition vec_next_capacity_safety_wit_2 :=
forall (cap: Z)  (PreH1 : (0 = 1)) (PreH2 : (cap = INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ False ”
.

Definition vec_next_capacity_safety_wit_3 :=
forall (cap: Z)  (PreH1 : (cap <> INT_MAX)) (PreH2 : (0 <= cap)) (PreH3 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (1073741823 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1073741823) ”
.

Definition vec_next_capacity_safety_wit_4 :=
forall (cap: Z)  (PreH1 : (cap > 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ ((cap + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cap + 1 )) ”
.

Definition vec_next_capacity_safety_wit_5 :=
forall (cap: Z)  (PreH1 : (cap > 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vec_next_capacity_safety_wit_6 :=
forall (cap: Z)  (PreH1 : (cap <= 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (((cap * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cap * 2 ) + 1 )) ”
.

Definition vec_next_capacity_safety_wit_7 :=
forall (cap: Z)  (PreH1 : (cap <= 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ ((cap * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cap * 2 )) ”
.

Definition vec_next_capacity_safety_wit_8 :=
forall (cap: Z)  (PreH1 : (cap <= 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition vec_next_capacity_safety_wit_9 :=
forall (cap: Z)  (PreH1 : (cap <= 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  ((( &( "cap" ) )) # Int  |-> cap)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vec_next_capacity_return_wit_1 :=
forall (cap: Z)  (PreH1 : (cap <= 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  TT && emp 
|--
  “ (cap < ((cap * 2 ) + 1 )) ”
  &&  “ (((cap * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ (((cap * 2 ) + 1 ) = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  emp
.

Definition vec_next_capacity_return_wit_2 :=
forall (cap: Z)  (PreH1 : (cap > 1073741823)) (PreH2 : (cap <> INT_MAX)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)),
  TT && emp 
|--
  “ (cap < (cap + 1 )) ”
  &&  “ ((cap + 1 ) <= INT_MAX) ”
  &&  “ ((cap + 1 ) = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  emp
.

Definition vec_next_capacity_partial_solve_wit_1 :=
forall (cap: Z)  (PreH1 : (cap = INT_MAX)) (PreH2 : (0 <= cap)) (PreH3 : (cap <= INT_MAX)),
  TT && emp 
|--
  “ (cap = INT_MAX) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  emp
.

(*----- Function veci_push -----*)

Definition veci_push_safety_wit_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition veci_push_safety_wit_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_safety_wit_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition veci_push_safety_wit_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_safety_wit_5 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition veci_push_safety_wit_6 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_safety_wit_7 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition veci_push_safety_wit_8 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_safety_wit_9 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition veci_push_safety_wit_10 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_entail_wit_1_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = retval)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
  ||
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
.

Definition veci_push_entail_wit_1_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = (cap + 1 ))) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
  ||
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
.

Definition veci_push_entail_wit_1_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = retval)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = (cap + 1 ))) (PreH8 : (cap > 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
  ||
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
.

Definition veci_push_entail_wit_1_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = (cap + 1 ))) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = (cap + 1 ))) (PreH8 : (cap > 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
  ||
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Int  |-> e))
.

Definition veci_push_entail_wit_1_5 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <> cap)) (PreH2 : (vec_buf_ok cap p )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l)) <> cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Int  |-> e)
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH6 : (((@Zlength Z) (l)) <> cap)) (PreH7 : (vec_buf_ok cap p )) (PreH8 : (cap <= INT_MAX)) (PreH9 : (((@Zlength Z) (l)) <= cap)) (PreH10 : (0 <= ((@Zlength Z) (l)))),
  TT && emp 
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  emp
).

Definition veci_push_entail_wit_1_5_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH6 : (((@Zlength Z) (l)) <> cap)) (PreH7 : (vec_buf_ok cap p )) (PreH8 : (cap <= INT_MAX)) (PreH9 : (((@Zlength Z) (l)) <= cap)) (PreH10 : (0 <= ((@Zlength Z) (l)))),
  (((@Zlength Z) (l)) < cap)
.

Definition veci_push_return_wit_1 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= ((cap * 2 ) + 1 )) ”
  &&  “ (vec_buf_ok ((cap * 2 ) + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition veci_push_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= ((cap * 2 ) + 1 )) ”
.

Definition veci_push_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (vec_buf_ok ((cap * 2 ) + 1 ) retval_2 ) ”
.

Definition veci_push_return_wit_1_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_return_wit_2 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition veci_push_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition veci_push_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition veci_push_return_wit_2_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_return_wit_3 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition veci_push_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition veci_push_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition veci_push_return_wit_3_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_return_wit_4 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition veci_push_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition veci_push_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition veci_push_return_wit_4_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_4_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (IntArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (IntArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_return_wit_5 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
|--
  (Veci.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= cap) ”
  &&  “ ((((@Zlength Z) (l)) + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (IntArray.undef_seg p ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition veci_push_return_wit_5_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_5_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= cap) ”
.

Definition veci_push_return_wit_5_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ ((((@Zlength Z) (l)) + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition veci_push_return_wit_5_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (IntArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  (IntArray.undef_seg p ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_partial_solve_wit_1 :=
forall (l: (@list Z)) (v: Z) ,
  (Veci.rep v l )
|--
  EX (p: Z)  (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition veci_push_partial_solve_wit_2 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) = cap)) (PreH2 : (vec_buf_ok cap p )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition veci_push_partial_solve_wit_3_pure :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = ((cap * 2 ) + 1 ))) (PreH4 : (cap <= 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
) \/
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap < retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval = ((cap * 2 ) + 1 ))) (PreH10 : (cap <= 1073741823)) (PreH11 : (((@Zlength Z) (l)) = cap)) (PreH12 : (vec_buf_ok cap p )) (PreH13 : (cap <= INT_MAX)) (PreH14 : (((@Zlength Z) (l)) <= cap)) (PreH15 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
).

Definition veci_push_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap < retval)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (retval = ((cap * 2 ) + 1 ))) (PreH10 : (cap <= 1073741823)) (PreH11 : (((@Zlength Z) (l)) = cap)) (PreH12 : (vec_buf_ok cap p )) (PreH13 : (cap <= INT_MAX)) (PreH14 : (((@Zlength Z) (l)) <= cap)) (PreH15 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
.

Definition veci_push_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = ((cap * 2 ) + 1 ))) (PreH4 : (cap <= 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap = cap) ”
  &&  “ (cap < retval) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (IntArray.seg p 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition veci_push_partial_solve_wit_3 := veci_push_partial_solve_wit_3_pure -> veci_push_partial_solve_wit_3_aux.

Definition veci_push_partial_solve_wit_4 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = (cap + 1 ))) (PreH4 : (cap > 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap = cap) ”
  &&  “ (cap < retval) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (IntArray.seg p 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition veci_push_partial_solve_wit_5 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition veci_push_partial_solve_wit_6 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = ((cap * 2 ) + 1 ))) (PreH11 : (cap <= 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition veci_push_partial_solve_wit_7 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = retval)) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition veci_push_partial_solve_wit_8 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (retval_2 <> 0)) (PreH5 : (cap < actual)) (PreH6 : (actual <= retval)) (PreH7 : (actual = (cap + 1 ))) (PreH8 : (cap < retval)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (retval = (cap + 1 ))) (PreH11 : (cap > 1073741823)) (PreH12 : (((@Zlength Z) (l)) = cap)) (PreH13 : (vec_buf_ok cap p )) (PreH14 : (cap <= INT_MAX)) (PreH15 : (((@Zlength Z) (l)) <= cap)) (PreH16 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  (IntArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> actual)
  **  (IntArray.seg retval_2 0 cap l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition veci_push_partial_solve_wit_9 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (e <= INT_MAX)) (PreH3 : (e >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  (IntArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  “ (e <= INT_MAX) ”
  &&  “ (e >= INT_MIN) ”
  &&  “ (((@Zlength Z) (l)) <> cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((p + (((@Zlength Z) (l)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  (IntArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> p)
.

(*----- Function vecp_new -----*)

Definition vecp_new_safety_wit_1 :=
forall (v: Z) ,
  ((( &( "v" ) )) # Ptr  |-> v)
  **  (Vecp.shell v )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vecp_new_safety_wit_2 :=
forall (v: Z) ,
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition vecp_new_return_wit_1 :=
(
forall (v: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
|--
  (Vecp.rep v (@nil Z) )
) \/
(
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  “ (0 <= ((@Zlength Z) ((@nil Z)))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) <= 4) ”
  &&  “ (vec_buf_ok 4 retval ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  (PtrArray.undef_seg retval ((@Zlength Z) ((@nil Z))) 4 )
  **  (PtrArray.seg retval 0 ((@Zlength Z) ((@nil Z))) (@nil Z) )
).

Definition vecp_new_return_wit_1_split_goal_1 :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  “ (0 <= ((@Zlength Z) ((@nil Z)))) ”
.

Definition vecp_new_return_wit_1_split_goal_2 :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  “ (((@Zlength Z) ((@nil Z))) <= 4) ”
.

Definition vecp_new_return_wit_1_split_goal_3 :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  “ (vec_buf_ok 4 retval ) ”
.

Definition vecp_new_return_wit_1_split_goal_4 :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
.

Definition vecp_new_return_wit_1_split_goal_spatial :=
forall (retval: Z)  (PreH1 : (retval <> 0)),
  (PtrArray.undef_full retval 4 )
|--
  (PtrArray.undef_seg retval ((@Zlength Z) ((@nil Z))) 4 )
  **  (PtrArray.seg retval 0 ((@Zlength Z) ((@nil Z))) (@nil Z) )
.

Definition vecp_new_partial_solve_wit_1 :=
forall (v: Z) ,
  (Vecp.shell v )
|--
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |->_)
.

Definition vecp_new_partial_solve_wit_2 :=
forall (v: Z) ,
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
|--
  “ (4 > 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
.

(*----- Function vecp_delete -----*)

Definition vecp_delete_return_wit_1 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  (Vecp.shell v )
.

Definition vecp_delete_partial_solve_wit_1 :=
forall (l: (@list Z)) (v: Z) ,
  (Vecp.rep v l )
|--
  EX (p: Z)  (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

Definition vecp_delete_partial_solve_wit_2_pure :=
(
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
) \/
(
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (vec_buf_ok cap p )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
).

Definition vecp_delete_partial_solve_wit_2_pure_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (vec_buf_ok cap p )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ ((cap = 0) -> (p = 0)) ”
.

Definition vecp_delete_partial_solve_wit_2_aux :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

Definition vecp_delete_partial_solve_wit_2 := vecp_delete_partial_solve_wit_2_pure -> vecp_delete_partial_solve_wit_2_aux.

(*----- Function vecp_begin -----*)

Definition vecp_begin_return_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
|--
  “ (p = p) ”
  &&  (Vecp.rep_ptr v p l )
.

Definition vecp_begin_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) ,
  (Vecp.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
.

(*----- Function vecp_size -----*)

Definition vecp_size_return_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (((@Zlength Z) (l)) = ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )
.

Definition vecp_size_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) ,
  (Vecp.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

(*----- Function vecp_resize -----*)

Definition vecp_resize_return_wit_1 :=
(
forall (p: Z) (l: (@list Z)) (v: Z) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> k)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  (Vecp.rep_ptr v p ((@sublist Z) (0) (k) (l)) )
) \/
(
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
  &&  “ (0 <= ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
  &&  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) <= cap) ”
  &&  “ (k = ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
  &&  (PtrArray.undef_seg p ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) ((@sublist Z) (0) (k) (l)) )
).

Definition vecp_resize_return_wit_1_split_goal_1 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) = k) ”
.

Definition vecp_resize_return_wit_1_split_goal_2 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (0 <= ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
.

Definition vecp_resize_return_wit_1_split_goal_3 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (((@Zlength Z) (((@sublist Z) (0) (k) (l)))) <= cap) ”
.

Definition vecp_resize_return_wit_1_split_goal_4 :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  “ (k = ((@Zlength Z) (((@sublist Z) (0) (k) (l))))) ”
.

Definition vecp_resize_return_wit_1_split_goal_spatial :=
forall (p: Z) (l: (@list Z)) (k: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap p )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (l)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (l)))) (PreH5 : (0 <= k)) (PreH6 : (k <= ((@Zlength Z) (l)))),
  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
|--
  (PtrArray.undef_seg p ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (((@sublist Z) (0) (k) (l)))) ((@sublist Z) (0) (k) (l)) )
.

Definition vecp_resize_partial_solve_wit_1 :=
forall (p: Z) (l: (@list Z)) (v: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= ((@Zlength Z) (l)))),
  (Vecp.rep_ptr v p l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |->_)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

(*----- Function vecp_push -----*)

Definition vecp_push_safety_wit_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition vecp_push_safety_wit_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_safety_wit_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition vecp_push_safety_wit_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_safety_wit_5 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition vecp_push_safety_wit_6 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_safety_wit_7 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition vecp_push_safety_wit_8 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_safety_wit_9 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (l)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (l)) + 1 )) ”
.

Definition vecp_push_safety_wit_10 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_entail_wit_1_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = retval)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
  ||
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
.

Definition vecp_push_entail_wit_1_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = (cap + 1 ))) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
  ||
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
.

Definition vecp_push_entail_wit_1_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = retval)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = (cap + 1 ))) (PreH8 : (cap > 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
  ||
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
.

Definition vecp_push_entail_wit_1_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (cap < actual)) (PreH3 : (actual <= retval)) (PreH4 : (actual = (cap + 1 ))) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = (cap + 1 ))) (PreH8 : (cap > 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  (EX (actual_2: Z) ,
  “ (((@Zlength Z) (l)) < actual_2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual_2) ”
  &&  “ (actual_2 <= retval) ”
  &&  “ (actual_2 = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual_2)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual_2 )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
  ||
  (“ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
  **  ((( &( "e" ) )) # Ptr  |-> e))
.

Definition vecp_push_entail_wit_1_5 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <> cap)) (PreH2 : (vec_buf_ok cap p )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  “ (((@Zlength Z) (l)) <> cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((( &( "e" ) )) # Ptr  |-> e)
) \/
(
forall (l: (@list Z)) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  TT && emp 
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  emp
).

Definition vecp_push_entail_wit_1_5_split_goal_1 :=
forall (l: (@list Z)) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH4 : (((@Zlength Z) (l)) <> cap)) (PreH5 : (vec_buf_ok cap p )) (PreH6 : (cap <= INT_MAX)) (PreH7 : (((@Zlength Z) (l)) <= cap)) (PreH8 : (0 <= ((@Zlength Z) (l)))),
  (((@Zlength Z) (l)) < cap)
.

Definition vecp_push_return_wit_1 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= ((cap * 2 ) + 1 )) ”
  &&  “ (vec_buf_ok ((cap * 2 ) + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition vecp_push_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= ((cap * 2 ) + 1 )) ”
.

Definition vecp_push_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ (vec_buf_ok ((cap * 2 ) + 1 ) retval_2 ) ”
.

Definition vecp_push_return_wit_1_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
|--
  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_return_wit_2 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition vecp_push_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition vecp_push_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition vecp_push_return_wit_2_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_return_wit_3 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition vecp_push_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition vecp_push_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition vecp_push_return_wit_3_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_return_wit_4 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg retval_2 (cap + 1 ) actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  (Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
  &&  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
  &&  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition vecp_push_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= (cap + 1 )) ”
.

Definition vecp_push_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ (vec_buf_ok (cap + 1 ) retval_2 ) ”
.

Definition vecp_push_return_wit_4_split_goal_4 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  “ ((cap + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_4_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg retval_2 0 (cap + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
|--
  (PtrArray.undef_seg retval_2 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) actual )
  **  (PtrArray.seg retval_2 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_return_wit_5 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (l)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
|--
  (Vecp.rep v ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= cap) ”
  &&  “ ((((@Zlength Z) (l)) + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
  &&  (PtrArray.undef_seg p ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
).

Definition vecp_push_return_wit_5_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (0 <= ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_5_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ (((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) <= cap) ”
.

Definition vecp_push_return_wit_5_split_goal_3 :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  “ ((((@Zlength Z) (l)) + 1 ) = ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z)))))))) ”
.

Definition vecp_push_return_wit_5_split_goal_spatial :=
forall (l: (@list Z)) (e: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  (PtrArray.seg p 0 (((@Zlength Z) (l)) + 1 ) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
|--
  (PtrArray.undef_seg p ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (((@app Z) (l) (((@cons Z) (e) ((@nil Z))))))) ((@app Z) (l) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_partial_solve_wit_1 :=
forall (l: (@list Z)) (v: Z) ,
  (Vecp.rep v l )
|--
  EX (p: Z)  (cap: Z) ,
  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition vecp_push_partial_solve_wit_2 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) = cap)) (PreH2 : (vec_buf_ok cap p )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition vecp_push_partial_solve_wit_3_pure :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = ((cap * 2 ) + 1 ))) (PreH4 : (cap <= 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
) \/
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
).

Definition vecp_push_partial_solve_wit_3_pure_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (l)) <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (((@Zlength Z) (l)) >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (cap < retval)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (retval = ((cap * 2 ) + 1 ))) (PreH8 : (cap <= 1073741823)) (PreH9 : (((@Zlength Z) (l)) = cap)) (PreH10 : (vec_buf_ok cap p )) (PreH11 : (cap <= INT_MAX)) (PreH12 : (((@Zlength Z) (l)) <= cap)) (PreH13 : (0 <= ((@Zlength Z) (l)))),
  ((( &( "new_cap" ) )) # Int  |-> retval)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((cap = 0) -> (p = 0)) ”
.

Definition vecp_push_partial_solve_wit_3_aux :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = ((cap * 2 ) + 1 ))) (PreH4 : (cap <= 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap = cap) ”
  &&  “ (cap < retval) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (PtrArray.seg p 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition vecp_push_partial_solve_wit_3 := vecp_push_partial_solve_wit_3_pure -> vecp_push_partial_solve_wit_3_aux.

Definition vecp_push_partial_solve_wit_4 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z)  (PreH1 : (cap < retval)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval = (cap + 1 ))) (PreH4 : (cap > 1073741823)) (PreH5 : (((@Zlength Z) (l)) = cap)) (PreH6 : (vec_buf_ok cap p )) (PreH7 : (cap <= INT_MAX)) (PreH8 : (((@Zlength Z) (l)) <= cap)) (PreH9 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
|--
  “ (0 <= cap) ”
  &&  “ (cap = cap) ”
  &&  “ (cap < retval) ”
  &&  “ ((cap = 0) -> (p = 0)) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (PtrArray.seg p 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
.

Definition vecp_push_partial_solve_wit_5 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition vecp_push_partial_solve_wit_6 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = ((cap * 2 ) + 1 ))) (PreH9 : (cap <= 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = ((cap * 2 ) + 1 )) ”
  &&  “ (cap <= 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition vecp_push_partial_solve_wit_7 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = retval)) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = retval) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition vecp_push_partial_solve_wit_8 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z) (retval: Z) (retval_2: Z) (actual: Z)  (PreH1 : (((@Zlength Z) (l)) < actual)) (PreH2 : (retval_2 <> 0)) (PreH3 : (cap < actual)) (PreH4 : (actual <= retval)) (PreH5 : (actual = (cap + 1 ))) (PreH6 : (cap < retval)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (retval = (cap + 1 ))) (PreH9 : (cap > 1073741823)) (PreH10 : (((@Zlength Z) (l)) = cap)) (PreH11 : (vec_buf_ok cap p )) (PreH12 : (cap <= INT_MAX)) (PreH13 : (((@Zlength Z) (l)) <= cap)) (PreH14 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  (PtrArray.undef_seg retval_2 cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
|--
  “ (((@Zlength Z) (l)) < actual) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (cap < actual) ”
  &&  “ (actual <= retval) ”
  &&  “ (actual = (cap + 1 )) ”
  &&  “ (cap < retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  “ (retval = (cap + 1 )) ”
  &&  “ (cap > 1073741823) ”
  &&  “ (((@Zlength Z) (l)) = cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((retval_2 + (((@Zlength Z) (l)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_missing_i retval_2 ((@Zlength Z) (l)) cap actual )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> actual)
  **  (PtrArray.seg retval_2 0 cap l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval_2)
.

Definition vecp_push_partial_solve_wit_9 :=
forall (l: (@list Z)) (v: Z) (p: Z) (cap: Z)  (PreH1 : (((@Zlength Z) (l)) < cap)) (PreH2 : (((@Zlength Z) (l)) <> cap)) (PreH3 : (vec_buf_ok cap p )) (PreH4 : (cap <= INT_MAX)) (PreH5 : (((@Zlength Z) (l)) <= cap)) (PreH6 : (0 <= ((@Zlength Z) (l)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  (PtrArray.undef_seg p ((@Zlength Z) (l)) cap )
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
|--
  “ (((@Zlength Z) (l)) < cap) ”
  &&  “ (((@Zlength Z) (l)) <> cap) ”
  &&  “ (vec_buf_ok cap p ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  (((p + (((@Zlength Z) (l)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_seg p (((@Zlength Z) (l)) + 1 ) cap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (l)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  (PtrArray.seg p 0 ((@Zlength Z) (l)) l )
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> p)
.

(*----- Function vecp_remove -----*)

Definition vecp_remove_safety_wit_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z)  (PreH1 : ((@In Z) e l )),
  ((( &( "j" ) )) # Int  |->_)
  **  (Vecp.rep_ptr v p l )
  **  ((( &( "ws" ) )) # Ptr  |-> p)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vecp_remove_safety_wit_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  (PtrArray.seg ws 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (l)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (l)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition vecp_remove_safety_wit_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  (PtrArray.seg ws 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (l)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (l)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_remove_safety_wit_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z) (retval: Z)  (PreH1 : (j >= retval)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : ((Znth (j - 0 ) l 0) = e)) (PreH4 : (vec_buf_ok cap ws )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))) (PreH8 : (vecp_remove_scan_inv e l j )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (l)))),
  (Vecp.rep_ptr v ws l )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ False ”
.

Definition vecp_remove_safety_wit_5 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (words_now)))) (PreH2 : (vecp_remove_shift_inv e l found j words_now )) (PreH3 : (0 <= j)) (PreH4 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
) \/
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (words_now)))) (PreH2 : (vecp_remove_shift_inv e l found j words_now )) (PreH3 : (0 <= j)) (PreH4 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
).

Definition vecp_remove_safety_wit_5_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (words_now)))) (PreH2 : (vecp_remove_shift_inv e l found j words_now )) (PreH3 : (0 <= j)) (PreH4 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
.

Definition vecp_remove_safety_wit_5_split_goal_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (words_now)))) (PreH2 : (vecp_remove_shift_inv e l found j words_now )) (PreH3 : (0 <= j)) (PreH4 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition vecp_remove_safety_wit_6 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (words_now)))) (PreH2 : (vecp_remove_shift_inv e l found j words_now )) (PreH3 : (0 <= j)) (PreH4 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_remove_safety_wit_7 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap ws )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (words_now)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (words_now)))) (PreH5 : (j < (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (PtrArray.full ws ((@Zlength Z) (words_now)) ((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now)) )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition vecp_remove_safety_wit_8 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap ws )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (words_now)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (words_now)))) (PreH5 : (j < (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (PtrArray.full ws ((@Zlength Z) (words_now)) ((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now)) )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_remove_safety_wit_9 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
) \/
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
).

Definition vecp_remove_safety_wit_9_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((j + 1 ) <= INT_MAX) ”
.

Definition vecp_remove_safety_wit_9_split_goal_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition vecp_remove_safety_wit_10 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_remove_safety_wit_11 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 - 1 )) ”
) \/
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 - 1 )) ”
).

Definition vecp_remove_safety_wit_11_split_goal_1 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((retval_2 - 1 ) <= INT_MAX) ”
.

Definition vecp_remove_safety_wit_11_split_goal_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ ((INT_MIN) <= (retval_2 - 1 )) ”
.

Definition vecp_remove_safety_wit_12 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "ws" ) )) # Ptr  |-> ws)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_remove_entail_wit_1 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (p: Z)  (PreH1 : ((@In Z) e l )),
  (Vecp.rep_ptr v p l )
|--
  “ (vecp_remove_scan_inv e l 0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v p l )
) \/
(
forall (l: (@list Z)) (e: Z)  (PreH1 : ((@In Z) e l )),
  TT && emp 
|--
  “ (0 < ((@Zlength Z) (l))) ”
  &&  “ (vecp_remove_scan_inv e l 0 ) ”
  &&  emp
).

Definition vecp_remove_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (e: Z)  (PreH1 : ((@In Z) e l )),
  (0 < ((@Zlength Z) (l)))
.

Definition vecp_remove_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (e: Z)  (PreH1 : ((@In Z) e l )),
  (vecp_remove_scan_inv e l 0 )
.

Definition vecp_remove_entail_wit_2 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  (PtrArray.seg ws 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (l)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (l)) cap )
|--
  “ (vecp_remove_scan_inv e l (j + 1 ) ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v ws l )
) \/
(
forall (l: (@list Z)) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  TT && emp 
|--
  “ ((j + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (vecp_remove_scan_inv e l (j + 1 ) ) ”
  &&  emp
).

Definition vecp_remove_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  ((j + 1 ) < ((@Zlength Z) (l)))
.

Definition vecp_remove_entail_wit_2_split_goal_2 :=
forall (l: (@list Z)) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) <> e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  (vecp_remove_scan_inv e l (j + 1 ) )
.

Definition vecp_remove_entail_wit_3 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z) (retval: Z)  (PreH1 : (j < retval)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : ((Znth (j - 0 ) l 0) = e)) (PreH4 : (vec_buf_ok cap ws )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))) (PreH8 : (vecp_remove_scan_inv e l j )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (l)))),
  (Vecp.rep_ptr v ws l )
|--
  EX (found: Z)  (words_now: (@list Z)) ,
  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (Vecp.rep_ptr v ws words_now )
) \/
(
forall (l: (@list Z)) (e: Z) (j: Z) (ws: Z) (cap: Z) (retval: Z)  (PreH1 : (j < retval)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : ((Znth (j - 0 ) l 0) = e)) (PreH4 : (vec_buf_ok cap ws )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))) (PreH8 : (vecp_remove_scan_inv e l j )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (l)))),
  TT && emp 
|--
  EX (found: Z) ,
  “ (vecp_remove_shift_inv (Znth (j - 0 ) l 0) l found j l ) ”
  &&  emp
).

Definition vecp_remove_entail_wit_4 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap ws )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (words_now)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (words_now)))) (PreH5 : (j < (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (PtrArray.full ws ((@Zlength Z) (words_now)) ((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now)) )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
|--
  EX (found_2: Z)  (words_now_2: (@list Z)) ,
  “ (vecp_remove_shift_inv e l found_2 (j + 1 ) words_now_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (words_now_2))) ”
  &&  (Vecp.rep_ptr v ws words_now_2 )
) \/
(
forall (l: (@list Z)) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap ws )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (words_now)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (words_now)))) (PreH5 : (j < (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  TT && emp 
|--
  EX (found_2: Z) ,
  “ (((@Zlength Z) (words_now)) = ((@Zlength Z) (((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now))))) ”
  &&  “ (vecp_remove_shift_inv e l found_2 (j + 1 ) ((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now)) ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (((@replace_Znth Z) (j) ((Znth ((j + 1 ) - 0 ) words_now 0)) (words_now))))) ”
  &&  emp
).

Definition vecp_remove_return_wit_1 :=
(
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (((@sublist Z) (0) ((retval_2 - 1 )) (words_now)))) = (retval_2 - 1 ))) (PreH2 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH3 : ((@first_occurrence Z) e l found )) (PreH4 : (1 <= ((@Zlength Z) (words_now)))) (PreH5 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH6 : (j >= (retval - 1 ))) (PreH7 : (retval = ((@Zlength Z) (words_now)))) (PreH8 : (vecp_remove_shift_inv e l found j words_now )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws ((@sublist Z) (0) ((retval_2 - 1 )) (words_now)) )
|--
  EX (k: Z) ,
  “ ((@first_occurrence Z) e l k ) ”
  &&  (Vecp.rep v ((@remove_nth Z) (k) (l)) )
) \/
(
forall (l: (@list Z)) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (((@sublist Z) (0) ((retval_2 - 1 )) (words_now)))) = (retval_2 - 1 ))) (PreH2 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH3 : ((@first_occurrence Z) e l found )) (PreH4 : (1 <= ((@Zlength Z) (words_now)))) (PreH5 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH6 : (j >= (retval - 1 ))) (PreH7 : (retval = ((@Zlength Z) (words_now)))) (PreH8 : (vecp_remove_shift_inv e l found j words_now )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (words_now)))),
  TT && emp 
|--
  EX (k: Z) ,
  “ (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (k) (l))) ”
  &&  “ ((@first_occurrence Z) e l k ) ”
  &&  emp
).

Definition vecp_remove_partial_solve_wit_1 :=
forall (l: (@list Z)) (v: Z) (e: Z)  (PreH1 : ((@In Z) e l )),
  (Vecp.rep v l )
|--
  EX (p: Z) ,
  “ ((@In Z) e l ) ”
  &&  (Vecp.rep_ptr v p l )
.

Definition vecp_remove_partial_solve_wit_2 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z)  (PreH1 : (vecp_remove_scan_inv e l j )) (PreH2 : (0 <= j)) (PreH3 : (j < ((@Zlength Z) (l)))),
  (Vecp.rep_ptr v ws l )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap ws ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (vecp_remove_scan_inv e l j ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (l))) ”
  &&  (((ws + (j * sizeof(PTR)))) # Ptr  |-> (Znth (j - 0 ) l 0))
  **  (PtrArray.missing_i ws j 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (l)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (l)) cap )
.

Definition vecp_remove_partial_solve_wit_3 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z)  (PreH1 : ((Znth (j - 0 ) l 0) = e)) (PreH2 : (vec_buf_ok cap ws )) (PreH3 : (cap <= INT_MAX)) (PreH4 : (((@Zlength Z) (l)) <= cap)) (PreH5 : (0 <= ((@Zlength Z) (l)))) (PreH6 : (vecp_remove_scan_inv e l j )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (l)))),
  (PtrArray.seg ws 0 ((@Zlength Z) (l)) l )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (l)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (l)) cap )
|--
  “ ((Znth (j - 0 ) l 0) = e) ”
  &&  “ (vec_buf_ok cap ws ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (vecp_remove_scan_inv e l j ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v ws l )
.

Definition vecp_remove_partial_solve_wit_4 :=
forall (l: (@list Z)) (v: Z) (e: Z) (j: Z) (ws: Z) (cap: Z) (retval: Z)  (PreH1 : (j < retval)) (PreH2 : (retval = ((@Zlength Z) (l)))) (PreH3 : ((Znth (j - 0 ) l 0) = e)) (PreH4 : (vec_buf_ok cap ws )) (PreH5 : (cap <= INT_MAX)) (PreH6 : (((@Zlength Z) (l)) <= cap)) (PreH7 : (0 <= ((@Zlength Z) (l)))) (PreH8 : (vecp_remove_scan_inv e l j )) (PreH9 : (0 <= j)) (PreH10 : (j < ((@Zlength Z) (l)))),
  (Vecp.rep_ptr v ws l )
|--
  “ (1 <> 0) ”
  &&  “ (j < retval) ”
  &&  “ (retval = ((@Zlength Z) (l))) ”
  &&  “ ((Znth (j - 0 ) l 0) = e) ”
  &&  “ (vec_buf_ok cap ws ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (l)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (vecp_remove_scan_inv e l j ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (l))) ”
  &&  (Vecp.rep_ptr v ws l )
.

Definition vecp_remove_partial_solve_wit_5 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (0 <= j)) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
|--
  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (Vecp.rep_ptr v ws words_now )
.

Definition vecp_remove_partial_solve_wit_6 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j < (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
|--
  EX (cap: Z) ,
  “ (vec_buf_ok cap ws ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (words_now)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (words_now))) ”
  &&  “ (j < (retval - 1 )) ”
  &&  “ (retval = ((@Zlength Z) (words_now))) ”
  &&  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (((ws + ((j + 1 ) * sizeof(PTR)))) # Ptr  |-> (Znth ((j + 1 ) - 0 ) words_now 0))
  **  (PtrArray.missing_i ws (j + 1 ) 0 ((@Zlength Z) (words_now)) words_now )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
.

Definition vecp_remove_partial_solve_wit_7 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (cap: Z)  (PreH1 : (vec_buf_ok cap ws )) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (words_now)) <= cap)) (PreH4 : (0 <= ((@Zlength Z) (words_now)))) (PreH5 : (j < (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (PtrArray.seg ws 0 ((@Zlength Z) (words_now)) words_now )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
|--
  “ (vec_buf_ok cap ws ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (((@Zlength Z) (words_now)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (words_now))) ”
  &&  “ (j < (retval - 1 )) ”
  &&  “ (retval = ((@Zlength Z) (words_now))) ”
  &&  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (((ws + (j * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i ws j 0 ((@Zlength Z) (words_now)) words_now )
  **  (PtrArray.undef_seg ws ((@Zlength Z) (words_now)) cap )
  **  (Vecp.header v ws ((@Zlength Z) (words_now)) cap )
.

Definition vecp_remove_partial_solve_wit_8 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : (j >= (retval - 1 ))) (PreH2 : (retval = ((@Zlength Z) (words_now)))) (PreH3 : (vecp_remove_shift_inv e l found j words_now )) (PreH4 : (0 <= j)) (PreH5 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
|--
  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (j >= (((@Zlength Z) (words_now)) - 1 )) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  “ (j >= (retval - 1 )) ”
  &&  “ (retval = ((@Zlength Z) (words_now))) ”
  &&  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (Vecp.rep_ptr v ws words_now )
.

Definition vecp_remove_partial_solve_wit_9 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z)  (PreH1 : ((@first_occurrence Z) e l found )) (PreH2 : (1 <= ((@Zlength Z) (words_now)))) (PreH3 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH4 : (j >= (retval - 1 ))) (PreH5 : (retval = ((@Zlength Z) (words_now)))) (PreH6 : (vecp_remove_shift_inv e l found j words_now )) (PreH7 : (0 <= j)) (PreH8 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
|--
  “ ((@first_occurrence Z) e l found ) ”
  &&  “ (1 <= ((@Zlength Z) (words_now))) ”
  &&  “ (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l))) ”
  &&  “ (j >= (retval - 1 )) ”
  &&  “ (retval = ((@Zlength Z) (words_now))) ”
  &&  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (Vecp.rep_ptr v ws words_now )
.

Definition vecp_remove_partial_solve_wit_10 :=
forall (l: (@list Z)) (v: Z) (e: Z) (found: Z) (words_now: (@list Z)) (j: Z) (ws: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = ((@Zlength Z) (words_now)))) (PreH2 : ((@first_occurrence Z) e l found )) (PreH3 : (1 <= ((@Zlength Z) (words_now)))) (PreH4 : (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))) (PreH5 : (j >= (retval - 1 ))) (PreH6 : (retval = ((@Zlength Z) (words_now)))) (PreH7 : (vecp_remove_shift_inv e l found j words_now )) (PreH8 : (0 <= j)) (PreH9 : (j < ((@Zlength Z) (words_now)))),
  (Vecp.rep_ptr v ws words_now )
|--
  “ (0 <= (retval_2 - 1 )) ”
  &&  “ ((retval_2 - 1 ) <= ((@Zlength Z) (words_now))) ”
  &&  “ (retval_2 = ((@Zlength Z) (words_now))) ”
  &&  “ ((@first_occurrence Z) e l found ) ”
  &&  “ (1 <= ((@Zlength Z) (words_now))) ”
  &&  “ (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l))) ”
  &&  “ (j >= (retval - 1 )) ”
  &&  “ (retval = ((@Zlength Z) (words_now))) ”
  &&  “ (vecp_remove_shift_inv e l found j words_now ) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (words_now))) ”
  &&  (Vecp.rep_ptr v ws words_now )
.

Definition vecp_remove_which_implies_wit_1 :=
(
forall (l: (@list Z)) (found: Z) (words_now: (@list Z)) (e: Z) (j: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (j >= (((@Zlength Z) (words_now)) - 1 ))) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((@first_occurrence Z) e l found ) ”
  &&  “ (1 <= ((@Zlength Z) (words_now))) ”
  &&  “ (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (l: (@list Z)) (found: Z) (words_now: (@list Z)) (e: Z) (j: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (j >= (((@Zlength Z) (words_now)) - 1 ))) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l))) ”
  &&  “ (1 <= ((@Zlength Z) (words_now))) ”
  &&  “ ((@first_occurrence Z) e l found ) ”
  &&  emp
).

Definition vecp_remove_which_implies_wit_1_split_goal_1 :=
forall (l: (@list Z)) (found: Z) (words_now: (@list Z)) (e: Z) (j: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (j >= (((@Zlength Z) (words_now)) - 1 ))) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  (((@sublist Z) (0) ((((@Zlength Z) (words_now)) - 1 )) (words_now)) = ((@remove_nth Z) (found) (l)))
.

Definition vecp_remove_which_implies_wit_1_split_goal_2 :=
forall (l: (@list Z)) (found: Z) (words_now: (@list Z)) (e: Z) (j: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (j >= (((@Zlength Z) (words_now)) - 1 ))) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  (1 <= ((@Zlength Z) (words_now)))
.

Definition vecp_remove_which_implies_wit_1_split_goal_3 :=
forall (l: (@list Z)) (found: Z) (words_now: (@list Z)) (e: Z) (j: Z)  (PreH1 : (vecp_remove_shift_inv e l found j words_now )) (PreH2 : (j >= (((@Zlength Z) (words_now)) - 1 ))) (PreH3 : (j < ((@Zlength Z) (words_now)))),
  ((@first_occurrence Z) e l found )
.

Module Type VC_Correct.

Include vec_qcp_Strategy_Correct.

Axiom proof_of_veci_new_safety_wit_1 : veci_new_safety_wit_1.
Axiom proof_of_veci_new_safety_wit_2 : veci_new_safety_wit_2.
Axiom proof_of_veci_new_safety_wit_3 : veci_new_safety_wit_3.
Axiom proof_of_veci_new_return_wit_1 : veci_new_return_wit_1.
Axiom proof_of_veci_new_partial_solve_wit_1 : veci_new_partial_solve_wit_1.
Axiom proof_of_veci_delete_return_wit_1 : veci_delete_return_wit_1.
Axiom proof_of_veci_delete_partial_solve_wit_1 : veci_delete_partial_solve_wit_1.
Axiom proof_of_veci_delete_partial_solve_wit_2_pure : veci_delete_partial_solve_wit_2_pure.
Axiom proof_of_veci_delete_partial_solve_wit_2 : veci_delete_partial_solve_wit_2.
Axiom proof_of_veci_begin_return_wit_1 : veci_begin_return_wit_1.
Axiom proof_of_veci_begin_partial_solve_wit_1 : veci_begin_partial_solve_wit_1.
Axiom proof_of_veci_size_return_wit_1 : veci_size_return_wit_1.
Axiom proof_of_veci_size_partial_solve_wit_1 : veci_size_partial_solve_wit_1.
Axiom proof_of_veci_resize_return_wit_1 : veci_resize_return_wit_1.
Axiom proof_of_veci_resize_partial_solve_wit_1 : veci_resize_partial_solve_wit_1.
Axiom proof_of_vec_next_capacity_safety_wit_1 : vec_next_capacity_safety_wit_1.
Axiom proof_of_vec_next_capacity_safety_wit_2 : vec_next_capacity_safety_wit_2.
Axiom proof_of_vec_next_capacity_safety_wit_3 : vec_next_capacity_safety_wit_3.
Axiom proof_of_vec_next_capacity_safety_wit_4 : vec_next_capacity_safety_wit_4.
Axiom proof_of_vec_next_capacity_safety_wit_5 : vec_next_capacity_safety_wit_5.
Axiom proof_of_vec_next_capacity_safety_wit_6 : vec_next_capacity_safety_wit_6.
Axiom proof_of_vec_next_capacity_safety_wit_7 : vec_next_capacity_safety_wit_7.
Axiom proof_of_vec_next_capacity_safety_wit_8 : vec_next_capacity_safety_wit_8.
Axiom proof_of_vec_next_capacity_safety_wit_9 : vec_next_capacity_safety_wit_9.
Axiom proof_of_vec_next_capacity_return_wit_1 : vec_next_capacity_return_wit_1.
Axiom proof_of_vec_next_capacity_return_wit_2 : vec_next_capacity_return_wit_2.
Axiom proof_of_vec_next_capacity_partial_solve_wit_1 : vec_next_capacity_partial_solve_wit_1.
Axiom proof_of_veci_push_safety_wit_1 : veci_push_safety_wit_1.
Axiom proof_of_veci_push_safety_wit_2 : veci_push_safety_wit_2.
Axiom proof_of_veci_push_safety_wit_3 : veci_push_safety_wit_3.
Axiom proof_of_veci_push_safety_wit_4 : veci_push_safety_wit_4.
Axiom proof_of_veci_push_safety_wit_5 : veci_push_safety_wit_5.
Axiom proof_of_veci_push_safety_wit_6 : veci_push_safety_wit_6.
Axiom proof_of_veci_push_safety_wit_7 : veci_push_safety_wit_7.
Axiom proof_of_veci_push_safety_wit_8 : veci_push_safety_wit_8.
Axiom proof_of_veci_push_safety_wit_9 : veci_push_safety_wit_9.
Axiom proof_of_veci_push_safety_wit_10 : veci_push_safety_wit_10.
Axiom proof_of_veci_push_entail_wit_1_1 : veci_push_entail_wit_1_1.
Axiom proof_of_veci_push_entail_wit_1_2 : veci_push_entail_wit_1_2.
Axiom proof_of_veci_push_entail_wit_1_3 : veci_push_entail_wit_1_3.
Axiom proof_of_veci_push_entail_wit_1_4 : veci_push_entail_wit_1_4.
Axiom proof_of_veci_push_entail_wit_1_5 : veci_push_entail_wit_1_5.
Axiom proof_of_veci_push_return_wit_1 : veci_push_return_wit_1.
Axiom proof_of_veci_push_return_wit_2 : veci_push_return_wit_2.
Axiom proof_of_veci_push_return_wit_3 : veci_push_return_wit_3.
Axiom proof_of_veci_push_return_wit_4 : veci_push_return_wit_4.
Axiom proof_of_veci_push_return_wit_5 : veci_push_return_wit_5.
Axiom proof_of_veci_push_partial_solve_wit_1 : veci_push_partial_solve_wit_1.
Axiom proof_of_veci_push_partial_solve_wit_2 : veci_push_partial_solve_wit_2.
Axiom proof_of_veci_push_partial_solve_wit_3_pure : veci_push_partial_solve_wit_3_pure.
Axiom proof_of_veci_push_partial_solve_wit_3 : veci_push_partial_solve_wit_3.
Axiom proof_of_veci_push_partial_solve_wit_4 : veci_push_partial_solve_wit_4.
Axiom proof_of_veci_push_partial_solve_wit_5 : veci_push_partial_solve_wit_5.
Axiom proof_of_veci_push_partial_solve_wit_6 : veci_push_partial_solve_wit_6.
Axiom proof_of_veci_push_partial_solve_wit_7 : veci_push_partial_solve_wit_7.
Axiom proof_of_veci_push_partial_solve_wit_8 : veci_push_partial_solve_wit_8.
Axiom proof_of_veci_push_partial_solve_wit_9 : veci_push_partial_solve_wit_9.
Axiom proof_of_vecp_new_safety_wit_1 : vecp_new_safety_wit_1.
Axiom proof_of_vecp_new_safety_wit_2 : vecp_new_safety_wit_2.
Axiom proof_of_vecp_new_return_wit_1 : vecp_new_return_wit_1.
Axiom proof_of_vecp_new_partial_solve_wit_1 : vecp_new_partial_solve_wit_1.
Axiom proof_of_vecp_new_partial_solve_wit_2 : vecp_new_partial_solve_wit_2.
Axiom proof_of_vecp_delete_return_wit_1 : vecp_delete_return_wit_1.
Axiom proof_of_vecp_delete_partial_solve_wit_1 : vecp_delete_partial_solve_wit_1.
Axiom proof_of_vecp_delete_partial_solve_wit_2_pure : vecp_delete_partial_solve_wit_2_pure.
Axiom proof_of_vecp_delete_partial_solve_wit_2 : vecp_delete_partial_solve_wit_2.
Axiom proof_of_vecp_begin_return_wit_1 : vecp_begin_return_wit_1.
Axiom proof_of_vecp_begin_partial_solve_wit_1 : vecp_begin_partial_solve_wit_1.
Axiom proof_of_vecp_size_return_wit_1 : vecp_size_return_wit_1.
Axiom proof_of_vecp_size_partial_solve_wit_1 : vecp_size_partial_solve_wit_1.
Axiom proof_of_vecp_resize_return_wit_1 : vecp_resize_return_wit_1.
Axiom proof_of_vecp_resize_partial_solve_wit_1 : vecp_resize_partial_solve_wit_1.
Axiom proof_of_vecp_push_safety_wit_1 : vecp_push_safety_wit_1.
Axiom proof_of_vecp_push_safety_wit_2 : vecp_push_safety_wit_2.
Axiom proof_of_vecp_push_safety_wit_3 : vecp_push_safety_wit_3.
Axiom proof_of_vecp_push_safety_wit_4 : vecp_push_safety_wit_4.
Axiom proof_of_vecp_push_safety_wit_5 : vecp_push_safety_wit_5.
Axiom proof_of_vecp_push_safety_wit_6 : vecp_push_safety_wit_6.
Axiom proof_of_vecp_push_safety_wit_7 : vecp_push_safety_wit_7.
Axiom proof_of_vecp_push_safety_wit_8 : vecp_push_safety_wit_8.
Axiom proof_of_vecp_push_safety_wit_9 : vecp_push_safety_wit_9.
Axiom proof_of_vecp_push_safety_wit_10 : vecp_push_safety_wit_10.
Axiom proof_of_vecp_push_entail_wit_1_1 : vecp_push_entail_wit_1_1.
Axiom proof_of_vecp_push_entail_wit_1_2 : vecp_push_entail_wit_1_2.
Axiom proof_of_vecp_push_entail_wit_1_3 : vecp_push_entail_wit_1_3.
Axiom proof_of_vecp_push_entail_wit_1_4 : vecp_push_entail_wit_1_4.
Axiom proof_of_vecp_push_entail_wit_1_5 : vecp_push_entail_wit_1_5.
Axiom proof_of_vecp_push_return_wit_1 : vecp_push_return_wit_1.
Axiom proof_of_vecp_push_return_wit_2 : vecp_push_return_wit_2.
Axiom proof_of_vecp_push_return_wit_3 : vecp_push_return_wit_3.
Axiom proof_of_vecp_push_return_wit_4 : vecp_push_return_wit_4.
Axiom proof_of_vecp_push_return_wit_5 : vecp_push_return_wit_5.
Axiom proof_of_vecp_push_partial_solve_wit_1 : vecp_push_partial_solve_wit_1.
Axiom proof_of_vecp_push_partial_solve_wit_2 : vecp_push_partial_solve_wit_2.
Axiom proof_of_vecp_push_partial_solve_wit_3_pure : vecp_push_partial_solve_wit_3_pure.
Axiom proof_of_vecp_push_partial_solve_wit_3 : vecp_push_partial_solve_wit_3.
Axiom proof_of_vecp_push_partial_solve_wit_4 : vecp_push_partial_solve_wit_4.
Axiom proof_of_vecp_push_partial_solve_wit_5 : vecp_push_partial_solve_wit_5.
Axiom proof_of_vecp_push_partial_solve_wit_6 : vecp_push_partial_solve_wit_6.
Axiom proof_of_vecp_push_partial_solve_wit_7 : vecp_push_partial_solve_wit_7.
Axiom proof_of_vecp_push_partial_solve_wit_8 : vecp_push_partial_solve_wit_8.
Axiom proof_of_vecp_push_partial_solve_wit_9 : vecp_push_partial_solve_wit_9.
Axiom proof_of_vecp_remove_safety_wit_1 : vecp_remove_safety_wit_1.
Axiom proof_of_vecp_remove_safety_wit_2 : vecp_remove_safety_wit_2.
Axiom proof_of_vecp_remove_safety_wit_3 : vecp_remove_safety_wit_3.
Axiom proof_of_vecp_remove_safety_wit_4 : vecp_remove_safety_wit_4.
Axiom proof_of_vecp_remove_safety_wit_5 : vecp_remove_safety_wit_5.
Axiom proof_of_vecp_remove_safety_wit_6 : vecp_remove_safety_wit_6.
Axiom proof_of_vecp_remove_safety_wit_7 : vecp_remove_safety_wit_7.
Axiom proof_of_vecp_remove_safety_wit_8 : vecp_remove_safety_wit_8.
Axiom proof_of_vecp_remove_safety_wit_9 : vecp_remove_safety_wit_9.
Axiom proof_of_vecp_remove_safety_wit_10 : vecp_remove_safety_wit_10.
Axiom proof_of_vecp_remove_safety_wit_11 : vecp_remove_safety_wit_11.
Axiom proof_of_vecp_remove_safety_wit_12 : vecp_remove_safety_wit_12.
Axiom proof_of_vecp_remove_entail_wit_1 : vecp_remove_entail_wit_1.
Axiom proof_of_vecp_remove_entail_wit_2 : vecp_remove_entail_wit_2.
Axiom proof_of_vecp_remove_entail_wit_3 : vecp_remove_entail_wit_3.
Axiom proof_of_vecp_remove_entail_wit_4 : vecp_remove_entail_wit_4.
Axiom proof_of_vecp_remove_return_wit_1 : vecp_remove_return_wit_1.
Axiom proof_of_vecp_remove_partial_solve_wit_1 : vecp_remove_partial_solve_wit_1.
Axiom proof_of_vecp_remove_partial_solve_wit_2 : vecp_remove_partial_solve_wit_2.
Axiom proof_of_vecp_remove_partial_solve_wit_3 : vecp_remove_partial_solve_wit_3.
Axiom proof_of_vecp_remove_partial_solve_wit_4 : vecp_remove_partial_solve_wit_4.
Axiom proof_of_vecp_remove_partial_solve_wit_5 : vecp_remove_partial_solve_wit_5.
Axiom proof_of_vecp_remove_partial_solve_wit_6 : vecp_remove_partial_solve_wit_6.
Axiom proof_of_vecp_remove_partial_solve_wit_7 : vecp_remove_partial_solve_wit_7.
Axiom proof_of_vecp_remove_partial_solve_wit_8 : vecp_remove_partial_solve_wit_8.
Axiom proof_of_vecp_remove_partial_solve_wit_9 : vecp_remove_partial_solve_wit_9.
Axiom proof_of_vecp_remove_partial_solve_wit_10 : vecp_remove_partial_solve_wit_10.
Axiom proof_of_vecp_remove_which_implies_wit_1 : vecp_remove_which_implies_wit_1.

End VC_Correct.
