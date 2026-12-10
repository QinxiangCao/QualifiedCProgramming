From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import vec_lib.
Local Open Scope sac.

Module Specs.
Module vecp_push.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "vecp_t";  * void], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX))) ”
  &&  (vecp_raw v buf cap xs )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (vecp_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End vecp_push.
Module vecp_resize.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "vecp_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (vecp_raw v buf cap xs )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  ((vecp_raw v buf cap ((@sublist Z) (0) (k) (xs)) )))
  F.
End vecp_resize.
Module vecp_size.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"], i32)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (xs))) ”
  &&  (store_vecp v xs )))
  F.
End vecp_size.
Module vecp_begin.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"],  *  * void)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v retval =>
  (EX (cap: Z) ,
  (vecp_raw v retval cap xs )))
  F.
End vecp_begin.
Module vecp_delete.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((store_vecp v xs )))
  (fun v (_ : unit) =>
  ((vecp_shell v )))
  F.
End vecp_delete.
Module vecp_new.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "vecp_t"], void)%ctype
  (fun v =>
  ((vecp_shell v )))
  (fun v (_ : unit) =>
  (EX (buf: Z) ,
  (vecp_raw v buf 4 (@nil Z) )))
  F.
End vecp_new.
Module veci_push.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as e)) =>
  (“ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX))) ”
  &&  (veci_raw v buf cap xs )))
  (fun '((_ as v), (_ as e)) (_ : unit) =>
  (EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (veci_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )))
  F.
End veci_push.
Module veci_resize.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (buf: Z),
ALL (cap: Z),
HoareFun ([ * struct "veci_t"; i32], void)%ctype
  (fun '((_ as v), (_ as k)) =>
  (“ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (veci_raw v buf cap xs )))
  (fun '((_ as v), (_ as k)) (_ : unit) =>
  ((veci_raw v buf cap ((@sublist Z) (0) (k) (xs)) )))
  F.
End veci_resize.
Module veci_size.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"], i32)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v retval =>
  (“ (retval = ((@Zlength Z) (xs))) ”
  &&  (store_veci v xs )))
  F.
End veci_size.
Module veci_begin.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"],  * i32)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v retval =>
  (EX (cap: Z) ,
  (veci_raw v retval cap xs )))
  F.
End veci_begin.
Module veci_delete.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((store_veci v xs )))
  (fun v (_ : unit) =>
  ((veci_shell v )))
  F.
End veci_delete.
Module veci_new.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "veci_t"], void)%ctype
  (fun v =>
  ((veci_shell v )))
  (fun v (_ : unit) =>
  (EX (buf: Z) ,
  (veci_raw v buf 4 (@nil Z) )))
  F.
End veci_new.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  (IntArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg ptr ((@Zlength Z) (xs)) cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_ptr : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  (PtrArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg ptr ((@Zlength Z) (xs)) cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module realloc.
Definition realloc_int : naive_C_Rules.Spec ([ * void; u32],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (oldcap: Z),
ALL (newcap: Z),
HoareFun ([ * void; u32],  * void)%ctype
  (fun '((_ as ptr), (_ as size)) =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= oldcap) ”
  &&  “ (oldcap <= newcap) ”
  &&  “ ((newcap * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ (size = (newcap * sizeof(INT) )) ”
  &&  “ (vec_alloc_ok sizeof(INT) newcap ) ”
  &&  (IntArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg ptr ((@Zlength Z) (xs)) oldcap )))
  (fun '((_ as ptr), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(INT) newcap ) ”
  &&  (IntArray.full retval ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg retval ((@Zlength Z) (xs)) newcap )))
  F.
Definition realloc_ptr : naive_C_Rules.Spec ([ * void; u32],  * void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
ALL (oldcap: Z),
ALL (newcap: Z),
HoareFun ([ * void; u32],  * void)%ctype
  (fun '((_ as ptr), (_ as size)) =>
  (“ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= oldcap) ”
  &&  “ (oldcap <= newcap) ”
  &&  “ ((newcap * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (size = (newcap * sizeof(PTR) )) ”
  &&  “ (vec_alloc_ok sizeof(PTR) newcap ) ”
  &&  (PtrArray.full ptr ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg ptr ((@Zlength Z) (xs)) oldcap )))
  (fun '((_ as ptr), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(PTR) newcap ) ”
  &&  (PtrArray.full retval ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg retval ((@Zlength Z) (xs)) newcap )))
  F.
End realloc.
Module malloc.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ ((cap * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_ptr : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ ((cap * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ (size = (cap * sizeof(PTR) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  (PtrArray.undef_full retval cap )))
  F.
End malloc.
End Specs.

Module FnPtrSpec.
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
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
Definition free_ptr : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_ptr.
End free.
Module realloc.
Definition realloc_int : Assertion :=
  func_ptr_spec ( &( "realloc" ) ) Specs.realloc.realloc_int.
Definition realloc_ptr : Assertion :=
  func_ptr_spec ( &( "realloc" ) ) Specs.realloc.realloc_ptr.
End realloc.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
Definition malloc_ptr : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_ptr.
End malloc.
End FnPtrSpec.

(*----- Function veci_new -----*)

Definition veci_new_safety_wit_1 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition veci_new_safety_wit_2 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition veci_new_return_wit_1 :=
(
forall (v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (vec_alloc_ok sizeof(INT) 4 )) (PreH3 : (v <> 0)),
  (IntArray.undef_full retval 4 )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (buf: Z) ,
  (veci_raw v buf 4 (@nil Z) )
) \/
(
forall (v: Z) (retval: Z)  (PreH1 : (4 <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (4 >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (vec_alloc_ok sizeof(INT) 4 )) (PreH7 : (v <> 0)),
  (IntArray.undef_full retval 4 )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (buf: Z) ,
  (veci_raw v buf 4 (@nil Z) )
).

Definition veci_new_partial_solve_wit_1 :=
forall (v: Z) ,
  (veci_shell v )
|--
  (veci_shell v )
.

Definition veci_new_partial_solve_wit_2 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (0 <= 4) ”
  &&  “ ((4 * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ ((sizeof(INT) * 4 ) = (4 * sizeof(INT) )) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
.

Definition veci_new_which_implies_wit_1 :=
(
forall (v: Z) ,
  (veci_shell v )
|--
  “ (v <> 0) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |->_)
) \/
(
forall (v: Z) ,
  (veci_shell v )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z) ,
  “ (v <> 0) ”
  &&  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> x_3)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> x_2)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> x)
).

(*----- Function veci_delete -----*)

Definition veci_delete_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (veci_shell v )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (veci_shell v )
).

Definition veci_delete_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (veci_shell v )
.

Definition veci_delete_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  (store_veci v xs )
.

Definition veci_delete_partial_solve_wit_2 :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
.

Definition veci_delete_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function veci_begin -----*)

Definition veci_begin_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (cap_2: Z) ,
  (veci_raw v buf cap_2 xs )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (cap_2: Z) ,
  (veci_raw v buf cap_2 xs )
).

Definition veci_begin_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  (store_veci v xs )
.

Definition veci_begin_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function veci_size -----*)

Definition veci_size_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (((@Zlength Z) (xs)) = ((@Zlength Z) (xs))) ”
  &&  (store_veci v xs )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (store_veci v xs )
).

Definition veci_size_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (store_veci v xs )
.

Definition veci_size_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  (store_veci v xs )
.

Definition veci_size_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_veci v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function veci_resize -----*)

Definition veci_resize_return_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(INT) cap )) (PreH8 : (0 <= k)) (PreH9 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (veci_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )) (PreH12 : (0 <= k)) (PreH13 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (veci_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
).

Definition veci_resize_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(INT) cap )) (PreH12 : (0 <= k)) (PreH13 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (veci_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
.

Definition veci_resize_partial_solve_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= ((@Zlength Z) (xs)))),
  (veci_raw v buf cap xs )
|--
  “ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (veci_raw v buf cap xs )
.

Definition veci_resize_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (4 <= cap) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (buf <> 0) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

Definition veci_resize_which_implies_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(INT) cap ) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (cap <= INT_MAX) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (4 <= cap) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (buf <> 0) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_7 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (v <> 0) ”
.

Definition veci_resize_which_implies_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
.

(*----- Function veci_push -----*)

Definition veci_push_safety_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (((cap * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cap * 2 ) + 1 )) ”
.

Definition veci_push_safety_wit_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((cap * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cap * 2 )) ”
.

Definition veci_push_safety_wit_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition veci_push_safety_wit_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_safety_wit_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ ((((@Zlength Z) (xs)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (xs)) + 1 )) ”
.

Definition veci_push_safety_wit_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition veci_push_entail_wit_1_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (vec_alloc_ok sizeof(INT) ((cap * 2 ) + 1 ) )) (PreH3 : (((@Zlength Z) (xs)) = cap)) (PreH4 : (v <> 0)) (PreH5 : (buf <> 0)) (PreH6 : (0 <= ((@Zlength Z) (xs)))) (PreH7 : (((@Zlength Z) (xs)) <= cap)) (PreH8 : (4 <= cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (vec_alloc_ok sizeof(INT) cap )) (PreH11 : (((@Zlength Z) (xs)) <= cap)) (PreH12 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  (IntArray.full retval ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg retval ((@Zlength Z) (xs)) ((cap * 2 ) + 1 ) )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (curbuf: Z)  (curcap: Z) ,
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
.

Definition veci_push_entail_wit_1_2 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (curbuf: Z)  (curcap: Z) ,
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  TT && emp 
|--
  “ ((((@Zlength Z) (xs)) < cap) -> ((buf = buf) /\ (cap = cap))) ”
  &&  “ (((@Zlength Z) (xs)) < cap) ”
  &&  emp
).

Definition veci_push_entail_wit_1_2_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((((@Zlength Z) (xs)) < cap) -> ((buf = buf) /\ (cap = cap)))
.

Definition veci_push_entail_wit_1_2_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  (((@Zlength Z) (xs)) < cap)
.

Definition veci_push_return_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z) (curbuf_2: Z) (curcap_2: Z)  (PreH1 : (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 )) (PreH2 : (v <> 0)) (PreH3 : (curbuf <> 0)) (PreH4 : (4 <= curcap)) (PreH5 : (curcap <= INT_MAX)) (PreH6 : (vec_alloc_ok sizeof(INT) curcap )) (PreH7 : (((@Zlength Z) (xs)) <= cap)) (PreH8 : (((@Zlength Z) (xs)) < curcap)) (PreH9 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (veci_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
|--
  EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (veci_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
.

Definition veci_push_partial_solve_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <= cap)) (PreH2 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  (veci_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX))) ”
  &&  (veci_raw v buf cap xs )
.

Definition veci_push_partial_solve_wit_2_pure :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2 ) + 1 ) ) ”
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH4 : (((cap * 2 ) + 1 ) <= INT_MAX)) (PreH5 : (e >= INT_MIN)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH8 : (((cap * 2 ) + 1 ) >= INT_MIN)) (PreH9 : (((@Zlength Z) (xs)) = cap)) (PreH10 : (v <> 0)) (PreH11 : (buf <> 0)) (PreH12 : (0 <= ((@Zlength Z) (xs)))) (PreH13 : (((@Zlength Z) (xs)) <= cap)) (PreH14 : (4 <= cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (vec_alloc_ok sizeof(INT) cap )) (PreH17 : (((@Zlength Z) (xs)) <= cap)) (PreH18 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2 ) + 1 ) ) ”
).

Definition veci_push_partial_solve_wit_2_pure_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (e <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH4 : (((cap * 2 ) + 1 ) <= INT_MAX)) (PreH5 : (e >= INT_MIN)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH8 : (((cap * 2 ) + 1 ) >= INT_MIN)) (PreH9 : (((@Zlength Z) (xs)) = cap)) (PreH10 : (v <> 0)) (PreH11 : (buf <> 0)) (PreH12 : (0 <= ((@Zlength Z) (xs)))) (PreH13 : (((@Zlength Z) (xs)) <= cap)) (PreH14 : (4 <= cap)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (vec_alloc_ok sizeof(INT) cap )) (PreH17 : (((@Zlength Z) (xs)) <= cap)) (PreH18 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  ((( &( "e" ) )) # Int  |-> e)
|--
  “ (vec_alloc_ok sizeof(INT) ((cap * 2 ) + 1 ) ) ”
.

Definition veci_push_partial_solve_wit_2_aux :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(INT) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX)))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (cap <= ((cap * 2 ) + 1 )) ”
  &&  “ ((((cap * 2 ) + 1 ) * sizeof(INT) ) <= UINT_MAX) ”
  &&  “ ((sizeof(INT) * ((cap * 2 ) + 1 ) ) = (((cap * 2 ) + 1 ) * sizeof(INT) )) ”
  &&  “ (vec_alloc_ok sizeof(INT) ((cap * 2 ) + 1 ) ) ”
  &&  “ (((@Zlength Z) (xs)) = cap) ”
  &&  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(INT) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(INT) ) <= UINT_MAX))) ”
  &&  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
.

Definition veci_push_partial_solve_wit_2 := veci_push_partial_solve_wit_2_pure -> veci_push_partial_solve_wit_2_aux.

Definition veci_push_partial_solve_wit_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
|--
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  (((curbuf + (((@Zlength Z) (xs)) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf ((@Zlength Z) (xs)) xs )
.

Definition veci_push_partial_solve_wit_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
|--
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
.

Definition veci_push_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(INT) cap ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (4 <= cap) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (buf <> 0) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

Definition veci_push_which_implies_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(INT) cap ) ”
.

Definition veci_push_which_implies_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (cap <= INT_MAX) ”
.

Definition veci_push_which_implies_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (4 <= cap) ”
.

Definition veci_push_which_implies_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
.

Definition veci_push_which_implies_wit_1_split_goal_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
.

Definition veci_push_which_implies_wit_1_split_goal_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (buf <> 0) ”
.

Definition veci_push_which_implies_wit_1_split_goal_7 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  “ (v <> 0) ”
.

Definition veci_push_which_implies_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (veci_raw v buf cap xs )
|--
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (IntArray.full buf ((@Zlength Z) (xs)) xs )
  **  (IntArray.undef_seg buf ((@Zlength Z) (xs)) cap )
.

Definition veci_push_which_implies_wit_2 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z) (e: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(INT) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
|--
  EX (curbuf_2: Z)  (curcap_2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 ) ”
  &&  (veci_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z) (e: Z)  (PreH1 : (curcap <= INT_MAX)) (PreH2 : ((((@Zlength Z) (xs)) + 1 ) <= INT_MAX)) (PreH3 : (curcap >= INT_MIN)) (PreH4 : ((((@Zlength Z) (xs)) + 1 ) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (curbuf <> 0)) (PreH7 : (4 <= curcap)) (PreH8 : (curcap <= INT_MAX)) (PreH9 : (vec_alloc_ok sizeof(INT) curcap )) (PreH10 : (((@Zlength Z) (xs)) <= cap)) (PreH11 : (((@Zlength Z) (xs)) < curcap)) (PreH12 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH13 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "veci_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "veci_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "veci_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (IntArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (IntArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
|--
  EX (curbuf_2: Z)  (curcap_2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 ) ”
  &&  (veci_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
).

(*----- Function vecp_new -----*)

Definition vecp_new_safety_wit_1 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vecp_new_safety_wit_2 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition vecp_new_return_wit_1 :=
(
forall (v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (vec_alloc_ok sizeof(PTR) 4 )) (PreH3 : (v <> 0)),
  (PtrArray.undef_full retval 4 )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (buf: Z) ,
  (vecp_raw v buf 4 (@nil Z) )
) \/
(
forall (v: Z) (retval: Z)  (PreH1 : (4 <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (4 >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (vec_alloc_ok sizeof(PTR) 4 )) (PreH7 : (v <> 0)),
  (PtrArray.undef_full retval 4 )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (buf: Z) ,
  (vecp_raw v buf 4 (@nil Z) )
).

Definition vecp_new_partial_solve_wit_1 :=
forall (v: Z) ,
  (vecp_shell v )
|--
  (vecp_shell v )
.

Definition vecp_new_partial_solve_wit_2 :=
forall (v: Z)  (PreH1 : (v <> 0)),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
|--
  “ (0 <= 4) ”
  &&  “ ((4 * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ ((sizeof(PTR) * 4 ) = (4 * sizeof(PTR) )) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> 0)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> 4)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
.

Definition vecp_new_which_implies_wit_1 :=
(
forall (v: Z) ,
  (vecp_shell v )
|--
  “ (v <> 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |->_)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |->_)
) \/
(
forall (v: Z) ,
  (vecp_shell v )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z) ,
  “ (v <> 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> x_3)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> x_2)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> x)
).

(*----- Function vecp_delete -----*)

Definition vecp_delete_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (vecp_shell v )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (vecp_shell v )
).

Definition vecp_delete_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
|--
  (vecp_shell v )
.

Definition vecp_delete_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  (store_vecp v xs )
.

Definition vecp_delete_partial_solve_wit_2 :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
.

Definition vecp_delete_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function vecp_begin -----*)

Definition vecp_begin_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (cap_2: Z) ,
  (vecp_raw v buf cap_2 xs )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (cap_2: Z) ,
  (vecp_raw v buf cap_2 xs )
).

Definition vecp_begin_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  (store_vecp v xs )
.

Definition vecp_begin_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function vecp_size -----*)

Definition vecp_size_return_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (((@Zlength Z) (xs)) = ((@Zlength Z) (xs))) ”
  &&  (store_vecp v xs )
) \/
(
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (store_vecp v xs )
).

Definition vecp_size_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (v: Z) (buf: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (store_vecp v xs )
.

Definition vecp_size_partial_solve_wit_1 :=
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  (store_vecp v xs )
.

Definition vecp_size_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (v: Z) ,
  (store_vecp v xs )
|--
  EX (buf: Z)  (cap: Z) ,
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

(*----- Function vecp_resize -----*)

Definition vecp_resize_return_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (v <> 0)) (PreH2 : (buf <> 0)) (PreH3 : (0 <= ((@Zlength Z) (xs)))) (PreH4 : (((@Zlength Z) (xs)) <= cap)) (PreH5 : (4 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : (vec_alloc_ok sizeof(PTR) cap )) (PreH8 : (0 <= k)) (PreH9 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (vecp_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )) (PreH12 : (0 <= k)) (PreH13 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (vecp_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
).

Definition vecp_resize_return_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (buf <> 0)) (PreH7 : (0 <= ((@Zlength Z) (xs)))) (PreH8 : (((@Zlength Z) (xs)) <= cap)) (PreH9 : (4 <= cap)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (vec_alloc_ok sizeof(PTR) cap )) (PreH12 : (0 <= k)) (PreH13 : (k <= ((@Zlength Z) (xs)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> k)
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  (vecp_raw v buf cap ((@sublist Z) (0) (k) (xs)) )
.

Definition vecp_resize_partial_solve_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (k: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= ((@Zlength Z) (xs)))),
  (vecp_raw v buf cap xs )
|--
  “ (0 <= k) ”
  &&  “ (k <= ((@Zlength Z) (xs))) ”
  &&  (vecp_raw v buf cap xs )
.

Definition vecp_resize_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (4 <= cap) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (buf <> 0) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

Definition vecp_resize_which_implies_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(PTR) cap ) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (cap <= INT_MAX) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (4 <= cap) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (buf <> 0) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_7 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (v <> 0) ”
.

Definition vecp_resize_which_implies_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
.

(*----- Function vecp_push -----*)

Definition vecp_push_safety_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (((cap * 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cap * 2 ) + 1 )) ”
.

Definition vecp_push_safety_wit_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((cap * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cap * 2 )) ”
.

Definition vecp_push_safety_wit_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition vecp_push_safety_wit_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |->_)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_safety_wit_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ ((((@Zlength Z) (xs)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Zlength Z) (xs)) + 1 )) ”
.

Definition vecp_push_safety_wit_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vecp_push_entail_wit_1_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (vec_alloc_ok sizeof(PTR) ((cap * 2 ) + 1 ) )) (PreH3 : (((@Zlength Z) (xs)) = cap)) (PreH4 : (v <> 0)) (PreH5 : (buf <> 0)) (PreH6 : (0 <= ((@Zlength Z) (xs)))) (PreH7 : (((@Zlength Z) (xs)) <= cap)) (PreH8 : (4 <= cap)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (vec_alloc_ok sizeof(PTR) cap )) (PreH11 : (((@Zlength Z) (xs)) <= cap)) (PreH12 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  (PtrArray.full retval ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg retval ((@Zlength Z) (xs)) ((cap * 2 ) + 1 ) )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> retval)
|--
  EX (curbuf: Z)  (curcap: Z) ,
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
.

Definition vecp_push_entail_wit_1_2 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  EX (curbuf: Z)  (curcap: Z) ,
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  TT && emp 
|--
  “ ((((@Zlength Z) (xs)) < cap) -> ((buf = buf) /\ (cap = cap))) ”
  &&  “ (((@Zlength Z) (xs)) < cap) ”
  &&  emp
).

Definition vecp_push_entail_wit_1_2_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((((@Zlength Z) (xs)) < cap) -> ((buf = buf) /\ (cap = cap)))
.

Definition vecp_push_entail_wit_1_2_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <> cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  (((@Zlength Z) (xs)) < cap)
.

Definition vecp_push_return_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z) (curbuf_2: Z) (curcap_2: Z)  (PreH1 : (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 )) (PreH2 : (v <> 0)) (PreH3 : (curbuf <> 0)) (PreH4 : (4 <= curcap)) (PreH5 : (curcap <= INT_MAX)) (PreH6 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH7 : (((@Zlength Z) (xs)) <= cap)) (PreH8 : (((@Zlength Z) (xs)) < curcap)) (PreH9 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (vecp_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
|--
  EX (buf2: Z)  (cap2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap buf2 cap2 ) ”
  &&  (vecp_raw v buf2 cap2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
.

Definition vecp_push_partial_solve_wit_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) <= cap)) (PreH2 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  (vecp_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX))) ”
  &&  (vecp_raw v buf cap xs )
.

Definition vecp_push_partial_solve_wit_2_pure :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2 ) + 1 ) ) ”
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (((cap * 2 ) + 1 ) <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH6 : (((cap * 2 ) + 1 ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (xs)) = cap)) (PreH8 : (v <> 0)) (PreH9 : (buf <> 0)) (PreH10 : (0 <= ((@Zlength Z) (xs)))) (PreH11 : (((@Zlength Z) (xs)) <= cap)) (PreH12 : (4 <= cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (vec_alloc_ok sizeof(PTR) cap )) (PreH15 : (((@Zlength Z) (xs)) <= cap)) (PreH16 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2 ) + 1 ) ) ”
).

Definition vecp_push_partial_solve_wit_2_pure_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (((@Zlength Z) (xs)) <= INT_MAX)) (PreH3 : (((cap * 2 ) + 1 ) <= INT_MAX)) (PreH4 : (cap >= INT_MIN)) (PreH5 : (((@Zlength Z) (xs)) >= INT_MIN)) (PreH6 : (((cap * 2 ) + 1 ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (xs)) = cap)) (PreH8 : (v <> 0)) (PreH9 : (buf <> 0)) (PreH10 : (0 <= ((@Zlength Z) (xs)))) (PreH11 : (((@Zlength Z) (xs)) <= cap)) (PreH12 : (4 <= cap)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (vec_alloc_ok sizeof(PTR) cap )) (PreH15 : (((@Zlength Z) (xs)) <= cap)) (PreH16 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((( &( "newsize" ) )) # Int  |-> ((cap * 2 ) + 1 ))
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  ((( &( "e" ) )) # Ptr  |-> e)
|--
  “ (vec_alloc_ok sizeof(PTR) ((cap * 2 ) + 1 ) ) ”
.

Definition vecp_push_partial_solve_wit_2_aux :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z)  (PreH1 : (((@Zlength Z) (xs)) = cap)) (PreH2 : (v <> 0)) (PreH3 : (buf <> 0)) (PreH4 : (0 <= ((@Zlength Z) (xs)))) (PreH5 : (((@Zlength Z) (xs)) <= cap)) (PreH6 : (4 <= cap)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (vec_alloc_ok sizeof(PTR) cap )) (PreH9 : (((@Zlength Z) (xs)) <= cap)) (PreH10 : ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX)))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (cap <= ((cap * 2 ) + 1 )) ”
  &&  “ ((((cap * 2 ) + 1 ) * sizeof(PTR) ) <= UINT_MAX) ”
  &&  “ ((sizeof(PTR) * ((cap * 2 ) + 1 ) ) = (((cap * 2 ) + 1 ) * sizeof(PTR) )) ”
  &&  “ (vec_alloc_ok sizeof(PTR) ((cap * 2 ) + 1 ) ) ”
  &&  “ (((@Zlength Z) (xs)) = cap) ”
  &&  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (((vec_growth_ok sizeof(PTR) cap ) /\ (cap <= 1073741823)) /\ ((((2 * cap ) + 1 ) * sizeof(PTR) ) <= UINT_MAX))) ”
  &&  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
.

Definition vecp_push_partial_solve_wit_2 := vecp_push_partial_solve_wit_2_pure -> vecp_push_partial_solve_wit_2_aux.

Definition vecp_push_partial_solve_wit_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg curbuf ((@Zlength Z) (xs)) curcap )
|--
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  (((curbuf + (((@Zlength Z) (xs)) * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf ((@Zlength Z) (xs)) xs )
.

Definition vecp_push_partial_solve_wit_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (e: Z) (curbuf: Z) (curcap: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
  **  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
|--
  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  “ (v <> 0) ”
  &&  “ (curbuf <> 0) ”
  &&  “ (4 <= curcap) ”
  &&  “ (curcap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) curcap ) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (((@Zlength Z) (xs)) < curcap) ”
  &&  “ ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap))) ”
  &&  “ ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 ))) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
.

Definition vecp_push_which_implies_wit_1 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (v <> 0) ”
  &&  “ (buf <> 0) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (4 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(PTR) cap ) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (4 <= cap) ”
  &&  “ (((@Zlength Z) (xs)) <= cap) ”
  &&  “ (0 <= ((@Zlength Z) (xs))) ”
  &&  “ (buf <> 0) ”
  &&  “ (v <> 0) ”
  &&  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
).

Definition vecp_push_which_implies_wit_1_split_goal_1 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (vec_alloc_ok sizeof(PTR) cap ) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_2 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (cap <= INT_MAX) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_3 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (4 <= cap) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_4 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (((@Zlength Z) (xs)) <= cap) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_5 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (0 <= ((@Zlength Z) (xs))) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_6 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (buf <> 0) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_7 :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  “ (v <> 0) ”
.

Definition vecp_push_which_implies_wit_1_split_goal_spatial :=
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) ,
  (vecp_raw v buf cap xs )
|--
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> ((@Zlength Z) (xs)))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> cap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> buf)
  **  (PtrArray.full buf ((@Zlength Z) (xs)) xs )
  **  (PtrArray.undef_seg buf ((@Zlength Z) (xs)) cap )
.

Definition vecp_push_which_implies_wit_2 :=
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z) (e: Z)  (PreH1 : (v <> 0)) (PreH2 : (curbuf <> 0)) (PreH3 : (4 <= curcap)) (PreH4 : (curcap <= INT_MAX)) (PreH5 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH6 : (((@Zlength Z) (xs)) <= cap)) (PreH7 : (((@Zlength Z) (xs)) < curcap)) (PreH8 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH9 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
|--
  EX (curbuf_2: Z)  (curcap_2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 ) ”
  &&  (vecp_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
) \/
(
forall (xs: (@list Z)) (buf: Z) (cap: Z) (v: Z) (curbuf: Z) (curcap: Z) (e: Z)  (PreH1 : (curcap <= INT_MAX)) (PreH2 : ((((@Zlength Z) (xs)) + 1 ) <= INT_MAX)) (PreH3 : (curcap >= INT_MIN)) (PreH4 : ((((@Zlength Z) (xs)) + 1 ) >= INT_MIN)) (PreH5 : (v <> 0)) (PreH6 : (curbuf <> 0)) (PreH7 : (4 <= curcap)) (PreH8 : (curcap <= INT_MAX)) (PreH9 : (vec_alloc_ok sizeof(PTR) curcap )) (PreH10 : (((@Zlength Z) (xs)) <= cap)) (PreH11 : (((@Zlength Z) (xs)) < curcap)) (PreH12 : ((((@Zlength Z) (xs)) < cap) -> ((curbuf = buf) /\ (curcap = cap)))) (PreH13 : ((((@Zlength Z) (xs)) = cap) -> (curcap = ((2 * cap ) + 1 )))),
  ((&((v)  # "vecp_t" ->ₛ "size")) # Int  |-> (((@Zlength Z) (xs)) + 1 ))
  **  ((&((v)  # "vecp_t" ->ₛ "cap")) # Int  |-> curcap)
  **  ((&((v)  # "vecp_t" ->ₛ "ptr")) # Ptr  |-> curbuf)
  **  (PtrArray.full curbuf (((@Zlength Z) (xs)) + 1 ) ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
  **  (PtrArray.undef_seg curbuf (((@Zlength Z) (xs)) + 1 ) curcap )
|--
  EX (curbuf_2: Z)  (curcap_2: Z) ,
  “ (vec_push_result ((@Zlength Z) (xs)) buf cap curbuf_2 curcap_2 ) ”
  &&  (vecp_raw v curbuf_2 curcap_2 ((@app Z) (xs) (((@cons Z) (e) ((@nil Z))))) )
).

Module Type VC_Correct.


Axiom proof_of_veci_new_safety_wit_1 : veci_new_safety_wit_1.
Axiom proof_of_veci_new_safety_wit_2 : veci_new_safety_wit_2.
Axiom proof_of_veci_new_return_wit_1 : veci_new_return_wit_1.
Axiom proof_of_veci_new_partial_solve_wit_1 : veci_new_partial_solve_wit_1.
Axiom proof_of_veci_new_partial_solve_wit_2 : veci_new_partial_solve_wit_2.
Axiom proof_of_veci_new_which_implies_wit_1 : veci_new_which_implies_wit_1.
Axiom proof_of_veci_delete_return_wit_1 : veci_delete_return_wit_1.
Axiom proof_of_veci_delete_partial_solve_wit_1 : veci_delete_partial_solve_wit_1.
Axiom proof_of_veci_delete_partial_solve_wit_2 : veci_delete_partial_solve_wit_2.
Axiom proof_of_veci_delete_which_implies_wit_1 : veci_delete_which_implies_wit_1.
Axiom proof_of_veci_begin_return_wit_1 : veci_begin_return_wit_1.
Axiom proof_of_veci_begin_partial_solve_wit_1 : veci_begin_partial_solve_wit_1.
Axiom proof_of_veci_begin_which_implies_wit_1 : veci_begin_which_implies_wit_1.
Axiom proof_of_veci_size_return_wit_1 : veci_size_return_wit_1.
Axiom proof_of_veci_size_partial_solve_wit_1 : veci_size_partial_solve_wit_1.
Axiom proof_of_veci_size_which_implies_wit_1 : veci_size_which_implies_wit_1.
Axiom proof_of_veci_resize_return_wit_1 : veci_resize_return_wit_1.
Axiom proof_of_veci_resize_partial_solve_wit_1 : veci_resize_partial_solve_wit_1.
Axiom proof_of_veci_resize_which_implies_wit_1 : veci_resize_which_implies_wit_1.
Axiom proof_of_veci_push_safety_wit_1 : veci_push_safety_wit_1.
Axiom proof_of_veci_push_safety_wit_2 : veci_push_safety_wit_2.
Axiom proof_of_veci_push_safety_wit_3 : veci_push_safety_wit_3.
Axiom proof_of_veci_push_safety_wit_4 : veci_push_safety_wit_4.
Axiom proof_of_veci_push_safety_wit_5 : veci_push_safety_wit_5.
Axiom proof_of_veci_push_safety_wit_6 : veci_push_safety_wit_6.
Axiom proof_of_veci_push_entail_wit_1_1 : veci_push_entail_wit_1_1.
Axiom proof_of_veci_push_entail_wit_1_2 : veci_push_entail_wit_1_2.
Axiom proof_of_veci_push_return_wit_1 : veci_push_return_wit_1.
Axiom proof_of_veci_push_partial_solve_wit_1 : veci_push_partial_solve_wit_1.
Axiom proof_of_veci_push_partial_solve_wit_2_pure : veci_push_partial_solve_wit_2_pure.
Axiom proof_of_veci_push_partial_solve_wit_2 : veci_push_partial_solve_wit_2.
Axiom proof_of_veci_push_partial_solve_wit_3 : veci_push_partial_solve_wit_3.
Axiom proof_of_veci_push_partial_solve_wit_4 : veci_push_partial_solve_wit_4.
Axiom proof_of_veci_push_which_implies_wit_1 : veci_push_which_implies_wit_1.
Axiom proof_of_veci_push_which_implies_wit_2 : veci_push_which_implies_wit_2.
Axiom proof_of_vecp_new_safety_wit_1 : vecp_new_safety_wit_1.
Axiom proof_of_vecp_new_safety_wit_2 : vecp_new_safety_wit_2.
Axiom proof_of_vecp_new_return_wit_1 : vecp_new_return_wit_1.
Axiom proof_of_vecp_new_partial_solve_wit_1 : vecp_new_partial_solve_wit_1.
Axiom proof_of_vecp_new_partial_solve_wit_2 : vecp_new_partial_solve_wit_2.
Axiom proof_of_vecp_new_which_implies_wit_1 : vecp_new_which_implies_wit_1.
Axiom proof_of_vecp_delete_return_wit_1 : vecp_delete_return_wit_1.
Axiom proof_of_vecp_delete_partial_solve_wit_1 : vecp_delete_partial_solve_wit_1.
Axiom proof_of_vecp_delete_partial_solve_wit_2 : vecp_delete_partial_solve_wit_2.
Axiom proof_of_vecp_delete_which_implies_wit_1 : vecp_delete_which_implies_wit_1.
Axiom proof_of_vecp_begin_return_wit_1 : vecp_begin_return_wit_1.
Axiom proof_of_vecp_begin_partial_solve_wit_1 : vecp_begin_partial_solve_wit_1.
Axiom proof_of_vecp_begin_which_implies_wit_1 : vecp_begin_which_implies_wit_1.
Axiom proof_of_vecp_size_return_wit_1 : vecp_size_return_wit_1.
Axiom proof_of_vecp_size_partial_solve_wit_1 : vecp_size_partial_solve_wit_1.
Axiom proof_of_vecp_size_which_implies_wit_1 : vecp_size_which_implies_wit_1.
Axiom proof_of_vecp_resize_return_wit_1 : vecp_resize_return_wit_1.
Axiom proof_of_vecp_resize_partial_solve_wit_1 : vecp_resize_partial_solve_wit_1.
Axiom proof_of_vecp_resize_which_implies_wit_1 : vecp_resize_which_implies_wit_1.
Axiom proof_of_vecp_push_safety_wit_1 : vecp_push_safety_wit_1.
Axiom proof_of_vecp_push_safety_wit_2 : vecp_push_safety_wit_2.
Axiom proof_of_vecp_push_safety_wit_3 : vecp_push_safety_wit_3.
Axiom proof_of_vecp_push_safety_wit_4 : vecp_push_safety_wit_4.
Axiom proof_of_vecp_push_safety_wit_5 : vecp_push_safety_wit_5.
Axiom proof_of_vecp_push_safety_wit_6 : vecp_push_safety_wit_6.
Axiom proof_of_vecp_push_entail_wit_1_1 : vecp_push_entail_wit_1_1.
Axiom proof_of_vecp_push_entail_wit_1_2 : vecp_push_entail_wit_1_2.
Axiom proof_of_vecp_push_return_wit_1 : vecp_push_return_wit_1.
Axiom proof_of_vecp_push_partial_solve_wit_1 : vecp_push_partial_solve_wit_1.
Axiom proof_of_vecp_push_partial_solve_wit_2_pure : vecp_push_partial_solve_wit_2_pure.
Axiom proof_of_vecp_push_partial_solve_wit_2 : vecp_push_partial_solve_wit_2.
Axiom proof_of_vecp_push_partial_solve_wit_3 : vecp_push_partial_solve_wit_3.
Axiom proof_of_vecp_push_partial_solve_wit_4 : vecp_push_partial_solve_wit_4.
Axiom proof_of_vecp_push_which_implies_wit_1 : vecp_push_which_implies_wit_1.
Axiom proof_of_vecp_push_which_implies_wit_2 : vecp_push_which_implies_wit_2.

End VC_Correct.
