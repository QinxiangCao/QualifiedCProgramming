From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_strategy_goal.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_strategy_proof.

Module Specs.
Module atype_unify.
Definition verify : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (M_post: RcState)  (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post ))
  (EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.
Definition final : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s_pre: sol),
ALL (raw: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (sol_compress_to raw s_pre ) ”
  &&  “ (sol_finite s_pre ) ”
  &&  “ (sol_no_loop raw ) ”
  &&  “ (rc_capacity 0 M raw t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) raw )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol)  (M_post: RcState) ,
  “ (retval = 0) ”
  &&  “ (sol_correct_iter tr1 tr2 s_pre s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  (store_world M_post )
  **  (store_compressed_solution M_post ( &( "res" ) ) s_post ))
  (EX (s_post_2: sol)  (M_post_2: RcState) ,
  “ (retval <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.
End atype_unify.
Module atype_unify2.
Definition default : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (M_post: RcState)  (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post ))
  (EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.
End atype_unify2.
Module atype_unify1.
Definition default : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (M_post: RcState)  (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 1 M s t1 t2 retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post ))
  (EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 1 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.
End atype_unify1.
Module atype_repr.
Definition default : naive_C_Rules.Spec ([i32],  * struct "atype")%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (p: Z),
ALL (tr: TypeTree),
HoareFun ([i32],  * struct "atype")%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M p (Node (3) (n) (0)) ) ”
  &&  “ (solution_at s n tr ) ”
  &&  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar (n)) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (n) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun n retval =>
  (EX (M_post: RcState)  (tr_out: TypeTree) ,
  “ (repr_result M s n retval M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval tr_out ) ”
  &&  “ (repr_rel_node s (TVar (n)) tr_out ) ”
  &&  “ (retain_rel M retval M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )))
  F.
End atype_repr.
Module type_var_occur.
Definition default : naive_C_Rules.Spec ([i32;  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (p: Z),
ALL (tr: TypeTree),
HoareFun ([i32;  * struct "atype"], i32)%ctype
  (fun '((_ as v), (_ as t)) =>
  (“ (0 <= v) ”
  &&  “ (v < 100) ”
  &&  “ (store_type M t tr ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M p (Node (3) (v) (0)) ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as v), (_ as t)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (not_occur_final s v tr ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  (“ (retval <> 0) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))))
  F.
End type_var_occur.
Module free_atype.
Definition nonnull : naive_C_Rules.Spec ([ * struct "atype"], void)%ctype :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"], void)%ctype
  (fun t =>
  (“ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world M )))
  (fun t (_ : unit) =>
  (EX (M_post: RcState) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )))
  F.
Definition null : naive_C_Rules.Spec ([ * struct "atype"], void)%ctype :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"], void)%ctype
  (fun t =>
  (“ (t = 0) ”
  &&  “ (rc_valid M ) ”
  &&  (store_world M )))
  (fun t (_ : unit) =>
  (EX (M_post: RcState) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )))
  F.
End free_atype.
Module copy_atype.
Definition open_var : naive_C_Rules.Spec ([ * struct "atype"],  * struct "atype")%ctype :=
  fun F =>
ALL (M: RcState),
ALL (p: Z),
ALL (v: Z),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  “ (node_at M p (Node (3) (v) (0)) ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M_post (payload_keys (p) ((Node (3) (v) (0)))) )))
  F.
Definition nonnull : naive_C_Rules.Spec ([ * struct "atype"],  * struct "atype")%ctype :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  (store_world M )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )))
  F.
Definition null : naive_C_Rules.Spec ([ * struct "atype"],  * struct "atype")%ctype :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (t = 0) ”
  &&  “ (rc_valid M ) ”
  &&  (store_world M )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )))
  F.
End copy_atype.
Module add_map.
Definition default : naive_C_Rules.Spec ([i32;  * struct "atype"], void)%ctype :=
  fun F =>
ALL (M: RcState),
ALL (M_old: RcState),
ALL (s: sol),
ALL (p: Z),
ALL (tr: TypeTree),
HoareFun ([i32;  * struct "atype"], void)%ctype
  (fun '((_ as n), (_ as t)) =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ forall (old : TypeTree), ~((solution_at s n old )) ”
  &&  “ (not_occur_final s n tr ) ”
  &&  “ (store_type M t tr ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M p (Node (3) (n) (0)) ) ”
  &&  “ (retain_rel M_old t M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_solution M_old ( &( "res" ) ) s )
  **  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (n) (0)))) )))
  (fun '((_ as n), (_ as t)) (_ : unit) =>
  (“ (store_type M t tr ) ”
  &&  “ (rc_valid (rc_publish (M) (t)) ) ”
  &&  “ (rc_preserves M_old (rc_publish (M) (t)) ) ”
  &&  “ (rc_reservations_same M_old (rc_publish (M) (t)) ) ”
  &&  (store_world (rc_publish (M) (t)) )
  **  (store_solution (rc_publish (M) (t)) ( &( "res" ) ) (sol_update (s) (n) (tr)) )))
  F.
End add_map.
Module get_map.
Definition default : naive_C_Rules.Spec ([i32],  * struct "atype")%ctype :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
HoareFun ([i32],  * struct "atype")%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  (store_solution M ( &( "res" ) ) s )))
  (fun n retval =>
(orp
  (EX (tr: TypeTree) ,
  “ (retval <> 0) ”
  &&  “ (solution_at s n tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  (store_solution M ( &( "res" ) ) s ))
  (“ (retval = 0) ”
  &&  “ forall (tr_2 : TypeTree), ~((solution_at s n tr_2 )) ”
  &&  (store_solution M ( &( "res" ) ) s ))))
  F.
End get_map.
Module free_atype_node.
Definition default : naive_C_Rules.Spec ([ * struct "atype"], void)%ctype :=
  fun F =>
ALL (n: TypeNode),
HoareFun ([ * struct "atype"], void)%ctype
  (fun t =>
  (((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n )))
  (fun t (_ : unit) =>
  (TT && emp ))
  F.
End free_atype_node.
End Specs.

Module FnPtrSpec.
Module atype_unify.
Definition verify : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.verify.
Definition final : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.final.
End atype_unify.
Module atype_unify2.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify2" ) ) Specs.atype_unify2.default.
End atype_unify2.
Module atype_unify1.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify1" ) ) Specs.atype_unify1.default.
End atype_unify1.
Module atype_repr.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_repr" ) ) Specs.atype_repr.default.
End atype_repr.
Module type_var_occur.
Definition default : Assertion :=
  func_ptr_spec ( &( "type_var_occur" ) ) Specs.type_var_occur.default.
End type_var_occur.
Module free_atype.
Definition nonnull : Assertion :=
  func_ptr_spec ( &( "free_atype" ) ) Specs.free_atype.nonnull.
Definition null : Assertion :=
  func_ptr_spec ( &( "free_atype" ) ) Specs.free_atype.null.
End free_atype.
Module copy_atype.
Definition open_var : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.open_var.
Definition nonnull : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.nonnull.
Definition null : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.null.
End copy_atype.
Module add_map.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_map" ) ) Specs.add_map.default.
End add_map.
Module get_map.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_map" ) ) Specs.get_map.default.
End get_map.
Module free_atype_node.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_atype_node" ) ) Specs.free_atype_node.default.
End free_atype_node.
End FnPtrSpec.

(*----- Function copy_atype -----*)

Definition copy_atype_safety_wit_1_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (rc_valid M )) (PreH3 : (0 < (rc_count (M) (t)))) (PreH4 : ((rc_count (M) (t)) < INT_MAX)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_atype_safety_wit_2_null :=
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (rc_valid M )),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_atype_safety_wit_3_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t <> 0)) (PreH3 : (rc_valid M )) (PreH4 : (0 < (rc_count (M) (t)))) (PreH5 : ((rc_count (M) (t)) < INT_MAX)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ False ”
.

Definition copy_atype_safety_wit_4_null :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ False ”
.

Definition copy_atype_safety_wit_5_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : (0 < (rc_count (M) (t)))) (PreH6 : ((rc_count (M) (t)) < INT_MAX)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (((rc_count (M) (t)) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((rc_count (M) (t)) + 1 )) ”
.

Definition copy_atype_safety_wit_6_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : (0 < (rc_count (M) (t)))) (PreH6 : ((rc_count (M) (t)) < INT_MAX)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition copy_atype_return_wit_1_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : (0 < (rc_count (M) (t)))) (PreH6 : ((rc_count (M) (t)) < INT_MAX)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) + 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  EX (M_post: RcState) ,
  “ (t = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) + 1 ) <= INT_MAX)) (PreH2 : (((rc_count (M) (t)) + 1 ) >= INT_MIN)) (PreH3 : (node_at M t n )) (PreH4 : (t <> 0)) (PreH5 : (t <> 0)) (PreH6 : (rc_valid M )) (PreH7 : (0 < (rc_count (M) (t)))) (PreH8 : ((rc_count (M) (t)) < INT_MAX)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) + 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  EX (M_post: RcState) ,
  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )
).

Definition copy_atype_return_wit_2_null :=
(
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  (store_world M )
|--
  EX (M_post: RcState) ,
  “ (t = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )
) \/
(
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  TT && emp 
|--
  EX (M_post: RcState) ,
  “ (retain_rel M 0 M ) ”
  &&  “ (rc_preserves M M ) ”
  &&  emp
).

Definition copy_atype_partial_solve_wit_1_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (t <> 0)) (PreH3 : (rc_valid M )) (PreH4 : (0 < (rc_count (M) (t)))) (PreH5 : ((rc_count (M) (t)) < INT_MAX)),
  (store_world M )
|--
  EX (n: TypeNode) ,
  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
.

(*----- Function free_atype -----*)

Definition free_atype_safety_wit_1_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (rc_valid M )) (PreH3 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_atype_safety_wit_2_null :=
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (rc_valid M )),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_atype_safety_wit_3_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t <> 0)) (PreH3 : (rc_valid M )) (PreH4 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ False ”
.

Definition free_atype_safety_wit_4_null :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  (store_world M )
|--
  “ False ”
.

Definition free_atype_safety_wit_5_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (((rc_count (M) (t)) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((rc_count (M) (t)) - 1 )) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (((rc_count (M) (t)) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((rc_count (M) (t)) - 1 )) ”
).

Definition free_atype_safety_wit_5_nonnull_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (((rc_count (M) (t)) - 1 ) <= INT_MAX) ”
.

Definition free_atype_safety_wit_5_nonnull_split_goal_2 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((INT_MIN) <= ((rc_count (M) (t)) - 1 )) ”
.

Definition free_atype_safety_wit_6_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition free_atype_safety_wit_7_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (node_at M t n )) (PreH2 : (t <> 0)) (PreH3 : (t <> 0)) (PreH4 : (rc_valid M )) (PreH5 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_atype_safety_wit_8_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH2 : (node_at M t n )) (PreH3 : (t <> 0)) (PreH4 : (t <> 0)) (PreH5 : (rc_valid M )) (PreH6 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition free_atype_safety_wit_9_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 1)) (PreH2 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH3 : (node_at M t n )) (PreH4 : (t <> 0)) (PreH5 : (t <> 0)) (PreH6 : (rc_valid M )) (PreH7 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition free_atype_entail_wit_1_1_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState) (M_post_2: RcState)  (PreH1 : (release_rel M_post (node_b (n)) M_post_2 )) (PreH2 : (rc_valid M_post_2 )) (PreH3 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH4 : (rc_valid M_post )) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH9 : (node_at M t n )) (PreH10 : (t <> 0)) (PreH11 : (t <> 0)) (PreH12 : (rc_valid M )) (PreH13 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post_2 )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  EX (M_post_3: RcState)  (n_2: TypeNode) ,
  “ (release_rel M t M_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n_2 )
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState) (M_post_2: RcState)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (release_rel M_post (node_b (n)) M_post_2 )) (PreH4 : (rc_valid M_post_2 )) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 1)) (PreH10 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH11 : (node_at M t n )) (PreH12 : (t <> 0)) (PreH13 : (t <> 0)) (PreH14 : (rc_valid M )) (PreH15 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post_2 )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
|--
  EX (M_post_3: RcState)  (n_2: TypeNode) ,
  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (release_rel M t M_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_node_payload t n_2 )
).

Definition free_atype_entail_wit_1_2_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState) (M_post_2: RcState)  (PreH1 : (release_rel M_post (node_b (n)) M_post_2 )) (PreH2 : (rc_valid M_post_2 )) (PreH3 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH4 : (rc_valid M_post )) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH10 : (node_at M t n )) (PreH11 : (t <> 0)) (PreH12 : (t <> 0)) (PreH13 : (rc_valid M )) (PreH14 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post_2 )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  EX (M_post_3: RcState)  (n_2: TypeNode) ,
  “ (release_rel M t M_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n_2 )
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState) (M_post_2: RcState)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (release_rel M_post (node_b (n)) M_post_2 )) (PreH4 : (rc_valid M_post_2 )) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 2)) (PreH10 : ((node_tag (n)) <> 1)) (PreH11 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH12 : (node_at M t n )) (PreH13 : (t <> 0)) (PreH14 : (t <> 0)) (PreH15 : (rc_valid M )) (PreH16 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post_2 )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
|--
  EX (M_post_3: RcState)  (n_2: TypeNode) ,
  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (release_rel M t M_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_node_payload t n_2 )
).

Definition free_atype_entail_wit_1_3_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH4 : (node_at M t n )) (PreH5 : (t <> 0)) (PreH6 : (t <> 0)) (PreH7 : (rc_valid M )) (PreH8 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  EX (M_post: RcState)  (n_2: TypeNode) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n_2 )
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH4 : (node_at M t n )) (PreH5 : (t <> 0)) (PreH6 : (t <> 0)) (PreH7 : (rc_valid M )) (PreH8 : ((rc_reserved (M) (t)) > 0)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  EX (M_post: RcState)  (n_2: TypeNode) ,
  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )
  **  (store_node_payload t n_2 )
).

Definition free_atype_return_wit_1_null :=
(
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  (store_world M )
|--
  EX (M_post: RcState) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )
) \/
(
forall (M: RcState) (t: Z)  (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M )),
  TT && emp 
|--
  EX (M_post: RcState) ,
  “ (release_rel M 0 M ) ”
  &&  emp
).

Definition free_atype_return_wit_2_nonnull :=
forall (M: RcState) (t: Z) (M_post: RcState) (n: TypeNode)  (PreH1 : (release_rel M t M_post )) (PreH2 : (rc_valid M_post )),
  (store_world M_post )
|--
  EX (M_post_2: RcState) ,
  “ (release_rel M t M_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  (store_world M_post_2 )
.

Definition free_atype_return_wit_3_nonnull :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <> 0)) (PreH2 : (node_at M t n )) (PreH3 : (t <> 0)) (PreH4 : (t <> 0)) (PreH5 : (rc_valid M )) (PreH6 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  EX (M_post: RcState) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH3 : (((rc_count (M) (t)) - 1 ) <> 0)) (PreH4 : (node_at M t n )) (PreH5 : (t <> 0)) (PreH6 : (t <> 0)) (PreH7 : (rc_valid M )) (PreH8 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  EX (M_post: RcState) ,
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  (store_world M_post )
).

Definition free_atype_partial_solve_wit_1_nonnull :=
forall (M: RcState) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (t <> 0)) (PreH3 : (rc_valid M )) (PreH4 : ((rc_reserved (M) (t)) > 0)),
  (store_world M )
|--
  EX (n: TypeNode) ,
  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> (rc_count (M) (t)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
.

Definition free_atype_partial_solve_wit_2_nonnull :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH2 : (node_at M t n )) (PreH3 : (t <> 0)) (PreH4 : (t <> 0)) (PreH5 : (rc_valid M )) (PreH6 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))) )
|--
  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_3_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH3 : (node_at M t n )) (PreH4 : (t <> 0)) (PreH5 : (t <> 0)) (PreH6 : (rc_valid M )) (PreH7 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH7 : (node_at M t n )) (PreH8 : (t <> 0)) (PreH9 : (t <> 0)) (PreH10 : (rc_valid M )) (PreH11 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
).

Definition free_atype_partial_solve_wit_3_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH7 : (node_at M t n )) (PreH8 : (t <> 0)) (PreH9 : (t <> 0)) (PreH10 : (rc_valid M )) (PreH11 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
.

Definition free_atype_partial_solve_wit_3_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH3 : (node_at M t n )) (PreH4 : (t <> 0)) (PreH5 : (t <> 0)) (PreH6 : (rc_valid M )) (PreH7 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ (rc_valid M ) ”
  &&  “ (node_at M t n ) ”
  &&  “ ((rc_count (M) (t)) = 1) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_3_nonnull := free_atype_partial_solve_wit_3_nonnull_pure -> free_atype_partial_solve_wit_3_nonnull_aux.

Definition free_atype_partial_solve_wit_4_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH3 : ((node_tag (n)) = 1)) (PreH4 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH5 : (node_at M t n )) (PreH6 : (t <> 0)) (PreH7 : (t <> 0)) (PreH8 : (rc_valid M )) (PreH9 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
  &&  “ ((node_a (n)) <> 0) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH9 : (node_at M t n )) (PreH10 : (t <> 0)) (PreH11 : (t <> 0)) (PreH12 : (rc_valid M )) (PreH13 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
  &&  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
).

Definition free_atype_partial_solve_wit_4_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH9 : (node_at M t n )) (PreH10 : (t <> 0)) (PreH11 : (t <> 0)) (PreH12 : (rc_valid M )) (PreH13 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
.

Definition free_atype_partial_solve_wit_4_nonnull_pure_split_goal_2 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH9 : (node_at M t n )) (PreH10 : (t <> 0)) (PreH11 : (t <> 0)) (PreH12 : (rc_valid M )) (PreH13 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
.

Definition free_atype_partial_solve_wit_4_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH3 : ((node_tag (n)) = 1)) (PreH4 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH5 : (node_at M t n )) (PreH6 : (t <> 0)) (PreH7 : (t <> 0)) (PreH8 : (rc_valid M )) (PreH9 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_4_nonnull := free_atype_partial_solve_wit_4_nonnull_pure -> free_atype_partial_solve_wit_4_nonnull_aux.

Definition free_atype_partial_solve_wit_5_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH2 : (rc_valid M_post )) (PreH3 : ((node_tag (n)) = 1)) (PreH4 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH7 : (node_at M t n )) (PreH8 : (t <> 0)) (PreH9 : (t <> 0)) (PreH10 : (rc_valid M )) (PreH11 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
  &&  “ ((node_b (n)) <> 0) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 1)) (PreH10 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH11 : (node_at M t n )) (PreH12 : (t <> 0)) (PreH13 : (t <> 0)) (PreH14 : (rc_valid M )) (PreH15 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
  &&  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
).

Definition free_atype_partial_solve_wit_5_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 1)) (PreH10 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH11 : (node_at M t n )) (PreH12 : (t <> 0)) (PreH13 : (t <> 0)) (PreH14 : (rc_valid M )) (PreH15 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
.

Definition free_atype_partial_solve_wit_5_nonnull_pure_split_goal_2 :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 1)) (PreH10 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH11 : (node_at M t n )) (PreH12 : (t <> 0)) (PreH13 : (t <> 0)) (PreH14 : (rc_valid M )) (PreH15 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
.

Definition free_atype_partial_solve_wit_5_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH2 : (rc_valid M_post )) (PreH3 : ((node_tag (n)) = 1)) (PreH4 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH5 : ((node_tag (n)) = 1)) (PreH6 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH7 : (node_at M t n )) (PreH8 : (t <> 0)) (PreH9 : (t <> 0)) (PreH10 : (rc_valid M )) (PreH11 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
  &&  “ (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_5_nonnull := free_atype_partial_solve_wit_5_nonnull_pure -> free_atype_partial_solve_wit_5_nonnull_aux.

Definition free_atype_partial_solve_wit_6_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH4 : (node_at M t n )) (PreH5 : (t <> 0)) (PreH6 : (t <> 0)) (PreH7 : (rc_valid M )) (PreH8 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : ((node_tag (n)) <> 1)) (PreH7 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH8 : (node_at M t n )) (PreH9 : (t <> 0)) (PreH10 : (t <> 0)) (PreH11 : (rc_valid M )) (PreH12 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
).

Definition free_atype_partial_solve_wit_6_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : ((node_tag (n)) <> 1)) (PreH7 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH8 : (node_at M t n )) (PreH9 : (t <> 0)) (PreH10 : (t <> 0)) (PreH11 : (rc_valid M )) (PreH12 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
  **  ((( &( "t" ) )) # Ptr  |-> t)
|--
  “ ((rc_count (M) (t)) = 1) ”
.

Definition free_atype_partial_solve_wit_6_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH4 : (node_at M t n )) (PreH5 : (t <> 0)) (PreH6 : (t <> 0)) (PreH7 : (rc_valid M )) (PreH8 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ (rc_valid M ) ”
  &&  “ (node_at M t n ) ”
  &&  “ ((rc_count (M) (t)) = 1) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_6_nonnull := free_atype_partial_solve_wit_6_nonnull_pure -> free_atype_partial_solve_wit_6_nonnull_aux.

Definition free_atype_partial_solve_wit_7_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH3 : ((node_tag (n)) = 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH6 : (node_at M t n )) (PreH7 : (t <> 0)) (PreH8 : (t <> 0)) (PreH9 : (rc_valid M )) (PreH10 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
  &&  “ ((node_a (n)) <> 0) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH10 : (node_at M t n )) (PreH11 : (t <> 0)) (PreH12 : (t <> 0)) (PreH13 : (rc_valid M )) (PreH14 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
  &&  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
).

Definition free_atype_partial_solve_wit_7_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH10 : (node_at M t n )) (PreH11 : (t <> 0)) (PreH12 : (t <> 0)) (PreH13 : (rc_valid M )) (PreH14 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
.

Definition free_atype_partial_solve_wit_7_nonnull_pure_split_goal_2 :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH10 : (node_at M t n )) (PreH11 : (t <> 0)) (PreH12 : (t <> 0)) (PreH13 : (rc_valid M )) (PreH14 : ((rc_reserved (M) (t)) > 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
.

Definition free_atype_partial_solve_wit_7_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH3 : ((node_tag (n)) = 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH6 : (node_at M t n )) (PreH7 : (t <> 0)) (PreH8 : (t <> 0)) (PreH9 : (rc_valid M )) (PreH10 : ((rc_reserved (M) (t)) > 0)),
  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_a (n)) <> 0) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((rc_reserved ((rc_delete (M) (t) (n))) ((node_a (n)))) > 0) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world (rc_delete (M) (t) (n)) )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_7_nonnull := free_atype_partial_solve_wit_7_nonnull_pure -> free_atype_partial_solve_wit_7_nonnull_aux.

Definition free_atype_partial_solve_wit_8_nonnull_pure :=
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH2 : (rc_valid M_post )) (PreH3 : ((node_tag (n)) = 2)) (PreH4 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : ((node_tag (n)) <> 1)) (PreH7 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH8 : (node_at M t n )) (PreH9 : (t <> 0)) (PreH10 : (t <> 0)) (PreH11 : (rc_valid M )) (PreH12 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
  &&  “ ((node_b (n)) <> 0) ”
) \/
(
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 2)) (PreH10 : ((node_tag (n)) <> 1)) (PreH11 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH12 : (node_at M t n )) (PreH13 : (t <> 0)) (PreH14 : (t <> 0)) (PreH15 : (rc_valid M )) (PreH16 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
  &&  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
).

Definition free_atype_partial_solve_wit_8_nonnull_pure_split_goal_1 :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 2)) (PreH10 : ((node_tag (n)) <> 1)) (PreH11 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH12 : (node_at M t n )) (PreH13 : (t <> 0)) (PreH14 : (t <> 0)) (PreH15 : (rc_valid M )) (PreH16 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
.

Definition free_atype_partial_solve_wit_8_nonnull_pure_split_goal_2 :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (((rc_count (M) (t)) - 1 ) <= INT_MAX)) (PreH2 : ((node_tag (n)) <= INT_MAX)) (PreH3 : (((rc_count (M) (t)) - 1 ) >= INT_MIN)) (PreH4 : ((node_tag (n)) >= INT_MIN)) (PreH5 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH9 : ((node_tag (n)) = 2)) (PreH10 : ((node_tag (n)) <> 1)) (PreH11 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH12 : (node_at M t n )) (PreH13 : (t <> 0)) (PreH14 : (t <> 0)) (PreH15 : (rc_valid M )) (PreH16 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
.

Definition free_atype_partial_solve_wit_8_nonnull_aux :=
forall (M: RcState) (t: Z) (n: TypeNode) (M_post: RcState)  (PreH1 : (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post )) (PreH2 : (rc_valid M_post )) (PreH3 : ((node_tag (n)) = 2)) (PreH4 : (rc_valid (rc_delete (M) (t) (n)) )) (PreH5 : ((node_tag (n)) = 2)) (PreH6 : ((node_tag (n)) <> 1)) (PreH7 : (((rc_count (M) (t)) - 1 ) = 0)) (PreH8 : (node_at M t n )) (PreH9 : (t <> 0)) (PreH10 : (t <> 0)) (PreH11 : (rc_valid M )) (PreH12 : ((rc_reserved (M) (t)) > 0)),
  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
|--
  “ ((node_b (n)) <> 0) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ ((rc_reserved (M_post) ((node_b (n)))) > 0) ”
  &&  “ (release_rel (rc_delete (M) (t) (n)) (node_a (n)) M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ (((rc_count (M) (t)) - 1 ) = 0) ”
  &&  “ (node_at M t n ) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ ((rc_reserved (M) (t)) > 0) ”
  &&  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((&((t)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> ((rc_count (M) (t)) - 1 ))
.

Definition free_atype_partial_solve_wit_8_nonnull := free_atype_partial_solve_wit_8_nonnull_pure -> free_atype_partial_solve_wit_8_nonnull_aux.

Definition free_atype_partial_solve_wit_9_nonnull :=
forall (M: RcState) (t: Z) (M_post: RcState) (n: TypeNode)  (PreH1 : (release_rel M t M_post )) (PreH2 : (rc_valid M_post )),
  (store_world M_post )
  **  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n )
|--
  “ (release_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  ((&((t)  # "atype" ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n )
  **  (store_world M_post )
.

Definition free_atype_which_implies_wit_1 :=
(
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 1)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
|--
  “ ((node_tag (n)) = 1) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
) \/
(
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 1)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  (store_world (rc_delete (M) (t) (n)) )
).

Definition free_atype_which_implies_wit_1_split_goal_1 :=
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 1)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
.

Definition free_atype_which_implies_wit_1_split_goal_spatial :=
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 1)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  (store_world (rc_delete (M) (t) (n)) )
.

Definition free_atype_which_implies_wit_2 :=
(
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 2)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))) )
|--
  “ ((node_tag (n)) = 2) ”
  &&  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world (rc_delete (M) (t) (n)) )
) \/
(
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 2)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
  &&  (store_world (rc_delete (M) (t) (n)) )
).

Definition free_atype_which_implies_wit_2_split_goal_1 :=
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 2)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  “ (rc_valid (rc_delete (M) (t) (n)) ) ”
.

Definition free_atype_which_implies_wit_2_split_goal_spatial :=
forall (M: RcState) (n: TypeNode) (t: Z)  (PreH1 : (rc_valid M )) (PreH2 : (node_at M t n )) (PreH3 : ((rc_count (M) (t)) = 1)) (PreH4 : ((rc_reserved (M) (t)) > 0)) (PreH5 : ((node_tag (n)) = 2)),
  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t) (Payload1))) (((@cons TypeFieldKey) ((field_key (t) (Payload0))) (((@cons TypeFieldKey) ((field_key (t) (Tag))) (((@cons TypeFieldKey) ((field_key (t) (RefCount))) ((@nil TypeFieldKey))))))))) )
|--
  (store_world (rc_delete (M) (t) (n)) )
.

(*----- Function atype_unify -----*)

Definition atype_unify_safety_wit_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= 3)) (PreH2 : (0 <= (node_tag (n)))) (PreH3 : (node_at M t1 n )) (PreH4 : (rc_valid M )) (PreH5 : (store_type M t1 tr1 )) (PreH6 : (store_type M t2 tr2 )) (PreH7 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify_safety_wit_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify_safety_wit_3 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify_entail_wit_1_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval = 0) ”
  &&  “ forall (tr_2 : TypeTree), ~((solution_at s (node_a (n)) tr_2 )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify_entail_wit_1_2 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval = 0) ”
  &&  “ forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval = 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify_entail_wit_1_2_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval = 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify_entail_wit_2_1 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval <> 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify_entail_wit_2_1_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval <> 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify_entail_wit_2_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr_2 : TypeTree), ~((solution_at s (node_a (n)) tr_2 ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  EX (tr: TypeTree) ,
  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify_return_wit_1 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 1 M s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (rc_capacity 0 M s t1 t2 )),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 1 M s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (rc_capacity 0 M s t1 t2 )),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 0 M s t1 t2 0 M_post s_post ) ”
  &&  emp
).

Definition atype_unify_return_wit_2 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 1 M s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (rc_reservations_same M M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 1 M s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (rc_reservations_same M M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 0 M s t1 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify_return_wit_3 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 1 M s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr1 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (rc_capacity 0 M s t1 t2 )) (PreH26 : (retval = 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 0 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 1 M s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr1 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (rc_capacity 0 M s t1 t2 )) (PreH26 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 0 M s t1 t2 0 M_post s_post ) ”
  &&  emp
).

Definition atype_unify_return_wit_4 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 1 M s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr1 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (rc_capacity 0 M s t1 t2 )) (PreH25 : (retval = 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 1 M s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr1 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (rc_capacity 0 M s t1 t2 )) (PreH25 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 0 M s t1 t2 retval_2 M_post s_post ) ”
  &&  emp
).

Definition atype_unify_return_wit_5 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr_out tr2 s s_post )) (PreH11 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr1 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t1 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (rc_capacity 0 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 0 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr_out tr2 s s_post )) (PreH11 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr1 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t1 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (rc_capacity 0 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 0 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
).

Definition atype_unify_return_wit_6 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t1 n )) (PreH15 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr1 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t1 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (rc_capacity 0 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t1 n )) (PreH15 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr1 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t1 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (rc_capacity 0 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
).

Definition atype_unify_partial_solve_wit_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z)  (PreH1 : (rc_valid M )) (PreH2 : (store_type M t1 tr1 )) (PreH3 : (store_type M t2 tr2 )) (PreH4 : (rc_capacity 0 M s t1 t2 )),
  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (n: TypeNode) ,
  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_3 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_a (n)) < 100)) (PreH2 : (0 <= (node_a (n)))) (PreH3 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (n = (Node (3) ((node_a (n))) (0)))) (PreH5 : (tr1 = (TVar ((node_a (n)))))) (PreH6 : ((node_tag (n)) = 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify_partial_solve_wit_4_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (solution_at s (node_a (n)) tr )) (PreH5 : (store_type M retval tr )) (PreH6 : ((node_a (n)) < 100)) (PreH7 : (0 <= (node_a (n)))) (PreH8 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH9 : (n = (Node (3) ((node_a (n))) (0)))) (PreH10 : (tr1 = (TVar ((node_a (n)))))) (PreH11 : ((node_tag (n)) = 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (rc_capacity 0 M s t1 t2 )) (PreH19 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
).

Definition atype_unify_partial_solve_wit_4_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (solution_at s (node_a (n)) tr )) (PreH5 : (store_type M retval tr )) (PreH6 : ((node_a (n)) < 100)) (PreH7 : (0 <= (node_a (n)))) (PreH8 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH9 : (n = (Node (3) ((node_a (n))) (0)))) (PreH10 : (tr1 = (TVar ((node_a (n)))))) (PreH11 : ((node_tag (n)) = 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (rc_capacity 0 M s t1 t2 )) (PreH19 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
.

Definition atype_unify_partial_solve_wit_4_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr1 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (rc_capacity 0 M s t1 t2 )) (PreH17 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a (n)))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_4 := atype_unify_partial_solve_wit_4_pure -> atype_unify_partial_solve_wit_4_aux.

Definition atype_unify_partial_solve_wit_5_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr1 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (rc_capacity 0 M s t1 t2 )) (PreH28 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 1 M_post s retval_2 t2 ) ”
  &&  “ (repr_rel_node s tr_out tr_out ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr1 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (rc_capacity 0 M s t1 t2 )) (PreH28 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr_out tr_out ) ”
  &&  “ (rc_capacity 1 M_post s retval_2 t2 ) ”
).

Definition atype_unify_partial_solve_wit_5_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr1 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (rc_capacity 0 M s t1 t2 )) (PreH28 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr_out tr_out ) ”
.

Definition atype_unify_partial_solve_wit_5_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr1 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (rc_capacity 0 M s t1 t2 )) (PreH28 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 1 M_post s retval_2 t2 ) ”
.

Definition atype_unify_partial_solve_wit_5_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr1 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (rc_capacity 0 M s t1 t2 )) (PreH28 : (retval <> 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (repr_rel_node s tr_out tr_out ) ”
  &&  “ (rc_capacity 1 M_post s retval_2 t2 ) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_5 := atype_unify_partial_solve_wit_5_pure -> atype_unify_partial_solve_wit_5_aux.

Definition atype_unify_partial_solve_wit_6_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 = 0)) (PreH8 : (unify_rel tr_out tr2 s s_post )) (PreH9 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH10 : (rc_valid M_post_2 )) (PreH11 : (rc_preserves M_post M_post_2 )) (PreH12 : (rc_reservations_same M_post M_post_2 )) (PreH13 : (node_at M_post t1 n )) (PreH14 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (store_type M_post t2 tr2 )) (PreH16 : (store_type M_post t1 tr1 )) (PreH17 : (store_type M_post retval tr )) (PreH18 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH19 : (rc_valid M_post )) (PreH20 : (rc_preserves M M_post )) (PreH21 : (store_type M_post retval_2 tr_out )) (PreH22 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH23 : (retain_rel M retval_2 M_post )) (PreH24 : (retval <> 0)) (PreH25 : (solution_at s (node_a (n)) tr )) (PreH26 : (store_type M retval tr )) (PreH27 : ((node_a (n)) < 100)) (PreH28 : (0 <= (node_a (n)))) (PreH29 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH30 : (n = (Node (3) ((node_a (n))) (0)))) (PreH31 : (tr1 = (TVar ((node_a (n)))))) (PreH32 : ((node_tag (n)) = 3)) (PreH33 : ((node_tag (n)) <= 3)) (PreH34 : (0 <= (node_tag (n)))) (PreH35 : (node_at M t1 n )) (PreH36 : (rc_valid M )) (PreH37 : (store_type M t1 tr1 )) (PreH38 : (store_type M t2 tr2 )) (PreH39 : (rc_capacity 0 M s t1 t2 )) (PreH40 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr_out tr2 s s_post )) (PreH11 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr1 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t1 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (rc_capacity 0 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (retval_2 <> 0) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
).

Definition atype_unify_partial_solve_wit_6_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr_out tr2 s s_post )) (PreH11 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr1 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t1 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (rc_capacity 0 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (retval_2 <> 0) ”
.

Definition atype_unify_partial_solve_wit_6_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr_out tr2 s s_post )) (PreH11 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr1 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t1 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (rc_capacity 0 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
.

Definition atype_unify_partial_solve_wit_6_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 = 0)) (PreH8 : (unify_rel tr_out tr2 s s_post )) (PreH9 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH10 : (rc_valid M_post_2 )) (PreH11 : (rc_preserves M_post M_post_2 )) (PreH12 : (rc_reservations_same M_post M_post_2 )) (PreH13 : (node_at M_post t1 n )) (PreH14 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (store_type M_post t2 tr2 )) (PreH16 : (store_type M_post t1 tr1 )) (PreH17 : (store_type M_post retval tr )) (PreH18 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH19 : (rc_valid M_post )) (PreH20 : (rc_preserves M M_post )) (PreH21 : (store_type M_post retval_2 tr_out )) (PreH22 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH23 : (retain_rel M retval_2 M_post )) (PreH24 : (retval <> 0)) (PreH25 : (solution_at s (node_a (n)) tr )) (PreH26 : (store_type M retval tr )) (PreH27 : ((node_a (n)) < 100)) (PreH28 : (0 <= (node_a (n)))) (PreH29 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH30 : (n = (Node (3) ((node_a (n))) (0)))) (PreH31 : (tr1 = (TVar ((node_a (n)))))) (PreH32 : ((node_tag (n)) = 3)) (PreH33 : ((node_tag (n)) <= 3)) (PreH34 : (0 <= (node_tag (n)))) (PreH35 : (node_at M t1 n )) (PreH36 : (rc_valid M )) (PreH37 : (store_type M t1 tr1 )) (PreH38 : (store_type M t2 tr2 )) (PreH39 : (rc_capacity 0 M s t1 t2 )) (PreH40 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  “ (retval_2 <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (node_at M_post_2 t1 n ) ”
  &&  “ (store_type M_post_2 retval_2 tr_out ) ”
  &&  “ (store_type M_post_2 retval tr ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr_out tr2 s s_post ) ”
  &&  “ (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M_post M_post_2 ) ”
  &&  “ (rc_reservations_same M_post M_post_2 ) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
.

Definition atype_unify_partial_solve_wit_6 := atype_unify_partial_solve_wit_6_pure -> atype_unify_partial_solve_wit_6_aux.

Definition atype_unify_partial_solve_wit_7_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (node_at M_post t1 n )) (PreH13 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post retval tr )) (PreH17 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH18 : (rc_valid M_post )) (PreH19 : (rc_preserves M M_post )) (PreH20 : (store_type M_post retval_2 tr_out )) (PreH21 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH22 : (retain_rel M retval_2 M_post )) (PreH23 : (retval <> 0)) (PreH24 : (solution_at s (node_a (n)) tr )) (PreH25 : (store_type M retval tr )) (PreH26 : ((node_a (n)) < 100)) (PreH27 : (0 <= (node_a (n)))) (PreH28 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH29 : (n = (Node (3) ((node_a (n))) (0)))) (PreH30 : (tr1 = (TVar ((node_a (n)))))) (PreH31 : ((node_tag (n)) = 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t1 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (rc_capacity 0 M s t1 t2 )) (PreH39 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t1 n )) (PreH15 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr1 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t1 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (rc_capacity 0 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (retval_2 <> 0) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
).

Definition atype_unify_partial_solve_wit_7_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t1 n )) (PreH15 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr1 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t1 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (rc_capacity 0 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (retval_2 <> 0) ”
.

Definition atype_unify_partial_solve_wit_7_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t1 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t1 n )) (PreH15 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr1 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t1 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (rc_capacity 0 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> retval_2)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
.

Definition atype_unify_partial_solve_wit_7_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (node_at M_post t1 n )) (PreH13 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post retval tr )) (PreH17 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH18 : (rc_valid M_post )) (PreH19 : (rc_preserves M M_post )) (PreH20 : (store_type M_post retval_2 tr_out )) (PreH21 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH22 : (retain_rel M retval_2 M_post )) (PreH23 : (retval <> 0)) (PreH24 : (solution_at s (node_a (n)) tr )) (PreH25 : (store_type M retval tr )) (PreH26 : ((node_a (n)) < 100)) (PreH27 : (0 <= (node_a (n)))) (PreH28 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH29 : (n = (Node (3) ((node_a (n))) (0)))) (PreH30 : (tr1 = (TVar ((node_a (n)))))) (PreH31 : ((node_tag (n)) = 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t1 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (rc_capacity 0 M s t1 t2 )) (PreH39 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  “ (retval_2 <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (node_at M_post_2 t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (node_at M_post_2 t1 n ) ”
  &&  “ (store_type M_post_2 retval_2 tr_out ) ”
  &&  “ (store_type M_post_2 retval tr ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (infer_result 1 M_post s retval_2 t2 retval_3 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M_post M_post_2 ) ”
  &&  “ (rc_reservations_same M_post M_post_2 ) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
.

Definition atype_unify_partial_solve_wit_7 := atype_unify_partial_solve_wit_7_pure -> atype_unify_partial_solve_wit_7_aux.

Definition atype_unify_partial_solve_wit_8_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr1 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (rc_capacity 0 M s t1 t2 )) (PreH18 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
).

Definition atype_unify_partial_solve_wit_8_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr1 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (rc_capacity 0 M s t1 t2 )) (PreH18 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr1 tr1 ) ”
.

Definition atype_unify_partial_solve_wit_8_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr1 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (rc_capacity 0 M s t1 t2 )) (PreH18 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 1 M s t1 t2 ) ”
.

Definition atype_unify_partial_solve_wit_8_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (rc_capacity 0 M s t1 t2 )) (PreH16 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  “ forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_8 := atype_unify_partial_solve_wit_8_pure -> atype_unify_partial_solve_wit_8_aux.

Definition atype_unify_partial_solve_wit_9_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t1 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
).

Definition atype_unify_partial_solve_wit_9_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t1 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (repr_rel_node s tr1 tr1 ) ”
.

Definition atype_unify_partial_solve_wit_9_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t1 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 1 M s t1 t2 ) ”
.

Definition atype_unify_partial_solve_wit_9_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (rc_capacity 0 M s t1 t2 )),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify_partial_solve_wit_9 := atype_unify_partial_solve_wit_9_pure -> atype_unify_partial_solve_wit_9_aux.

(*----- Function atype_unify1 -----*)

Definition atype_unify1_safety_wit_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= 3)) (PreH2 : (0 <= (node_tag (n)))) (PreH3 : (node_at M t2 n )) (PreH4 : (rc_valid M )) (PreH5 : (store_type M t1 tr1 )) (PreH6 : (store_type M t2 tr2 )) (PreH7 : (repr_rel_node s tr1 tr1 )) (PreH8 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify1_safety_wit_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify1_safety_wit_3 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify1_entail_wit_1_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval = 0) ”
  &&  “ forall (tr_2 : TypeTree), ~((solution_at s (node_a (n)) tr_2 )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify1_entail_wit_1_2 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval = 0) ”
  &&  “ forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval = 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify1_entail_wit_1_2_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval = 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify1_entail_wit_2_1 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval <> 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify1_entail_wit_2_1_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval <> 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify1_entail_wit_2_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr_2 : TypeTree), ~((solution_at s (node_a (n)) tr_2 ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  EX (tr: TypeTree) ,
  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify1_return_wit_1 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 2 M s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t2 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M s t1 t2 )),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 1 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 2 M s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t2 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M s t1 t2 )),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 1 M s t1 t2 0 M_post s_post ) ”
  &&  emp
).

Definition atype_unify1_return_wit_2 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 2 M s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (rc_reservations_same M M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 1 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 2 M s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (rc_reservations_same M M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 1 M s t1 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify1_return_wit_3 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 2 M s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr2 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t2 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (rc_capacity 1 M s t1 t2 )) (PreH27 : (retval = 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 1 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 2 M s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr2 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t2 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (rc_capacity 1 M s t1 t2 )) (PreH27 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 1 M s t1 t2 0 M_post s_post ) ”
  &&  emp
).

Definition atype_unify1_return_wit_4 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 2 M s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr2 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t2 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (rc_capacity 1 M s t1 t2 )) (PreH26 : (retval = 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 1 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (retval_2: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 2 M s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (rc_reservations_same M M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr2 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t2 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (rc_capacity 1 M s t1 t2 )) (PreH26 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 1 M s t1 t2 retval_2 M_post s_post ) ”
  &&  emp
).

Definition atype_unify1_return_wit_5 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr1 tr_out s s_post )) (PreH11 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t2 n )) (PreH16 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr2 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t2 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (repr_rel_node s tr1 tr1 )) (PreH42 : (rc_capacity 1 M s t1 t2 )) (PreH43 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 1 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr1 tr_out s s_post )) (PreH11 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t2 n )) (PreH16 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr2 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t2 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (repr_rel_node s tr1 tr1 )) (PreH42 : (rc_capacity 1 M s t1 t2 )) (PreH43 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_2 ) ”
  &&  “ (infer_result 1 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
).

Definition atype_unify1_return_wit_6 :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t2 n )) (PreH15 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr2 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t2 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (repr_rel_node s tr1 tr1 )) (PreH41 : (rc_capacity 1 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 <> 0) ”
  &&  “ (infer_result 1 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol) (M_post_3: RcState)  (PreH1 : (release_rel M_post_2 retval_2 M_post_3 )) (PreH2 : (rc_valid M_post_3 )) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t2 n )) (PreH15 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr2 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t2 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (repr_rel_node s tr1 tr1 )) (PreH41 : (rc_capacity 1 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_3 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  EX (M_post_4: RcState)  (s_post_2: sol) ,
  “ (retval_3 <> 0) ”
  &&  “ (infer_result 1 M s t1 t2 retval_3 M_post_4 s_post_2 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M M_post_4 ) ”
  &&  “ (rc_reservations_same M M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_2 )
).

Definition atype_unify1_partial_solve_wit_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z)  (PreH1 : (rc_valid M )) (PreH2 : (store_type M t1 tr1 )) (PreH3 : (store_type M t2 tr2 )) (PreH4 : (repr_rel_node s tr1 tr1 )) (PreH5 : (rc_capacity 1 M s t1 t2 )),
  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (n: TypeNode) ,
  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t2 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_3 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_a (n)) < 100)) (PreH2 : (0 <= (node_a (n)))) (PreH3 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (n = (Node (3) ((node_a (n))) (0)))) (PreH5 : (tr2 = (TVar ((node_a (n)))))) (PreH6 : ((node_tag (n)) = 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t2 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify1_partial_solve_wit_4_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (solution_at s (node_a (n)) tr )) (PreH5 : (store_type M retval tr )) (PreH6 : ((node_a (n)) < 100)) (PreH7 : (0 <= (node_a (n)))) (PreH8 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH9 : (n = (Node (3) ((node_a (n))) (0)))) (PreH10 : (tr2 = (TVar ((node_a (n)))))) (PreH11 : ((node_tag (n)) = 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t2 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (rc_capacity 1 M s t1 t2 )) (PreH20 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
).

Definition atype_unify1_partial_solve_wit_4_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (solution_at s (node_a (n)) tr )) (PreH5 : (store_type M retval tr )) (PreH6 : ((node_a (n)) < 100)) (PreH7 : (0 <= (node_a (n)))) (PreH8 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH9 : (n = (Node (3) ((node_a (n))) (0)))) (PreH10 : (tr2 = (TVar ((node_a (n)))))) (PreH11 : ((node_tag (n)) = 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t2 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (rc_capacity 1 M s t1 t2 )) (PreH20 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a ((Node (3) ((node_a (n))) (0)))))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
.

Definition atype_unify1_partial_solve_wit_4_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree)  (PreH1 : (retval <> 0)) (PreH2 : (solution_at s (node_a (n)) tr )) (PreH3 : (store_type M retval tr )) (PreH4 : ((node_a (n)) < 100)) (PreH5 : (0 <= (node_a (n)))) (PreH6 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (n = (Node (3) ((node_a (n))) (0)))) (PreH8 : (tr2 = (TVar ((node_a (n)))))) (PreH9 : ((node_tag (n)) = 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t2 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M s t1 t2 )) (PreH18 : (retval <> 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ forall (q : Z), forall (out_tr : TypeTree), (((store_type M q out_tr ) /\ (repr_rel_node s (TVar ((node_a (n)))) out_tr )) -> ((rc_count (M) (q)) < INT_MAX)) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_4 := atype_unify1_partial_solve_wit_4_pure -> atype_unify1_partial_solve_wit_4_aux.

Definition atype_unify1_partial_solve_wit_5_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t2 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (rc_capacity 1 M s t1 t2 )) (PreH29 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (rc_capacity 2 M_post s t1 retval_2 ) ”
  &&  “ (repr_rel_node s tr_out tr_out ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t2 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (rc_capacity 1 M s t1 t2 )) (PreH29 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (repr_rel_node s tr_out tr_out ) ”
  &&  “ (rc_capacity 2 M_post s t1 retval_2 ) ”
).

Definition atype_unify1_partial_solve_wit_5_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t2 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (rc_capacity 1 M s t1 t2 )) (PreH29 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (repr_rel_node s tr_out tr_out ) ”
.

Definition atype_unify1_partial_solve_wit_5_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t2 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (rc_capacity 1 M s t1 t2 )) (PreH29 : (retval <> 0)),
  ((( &( "r" ) )) # Int  |->_)
  **  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (rc_capacity 2 M_post s t1 retval_2 ) ”
.

Definition atype_unify1_partial_solve_wit_5_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree)  (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post retval tr )) (PreH6 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (store_type M_post retval_2 tr_out )) (PreH10 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH11 : (retain_rel M retval_2 M_post )) (PreH12 : (retval <> 0)) (PreH13 : (solution_at s (node_a (n)) tr )) (PreH14 : (store_type M retval tr )) (PreH15 : ((node_a (n)) < 100)) (PreH16 : (0 <= (node_a (n)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH18 : (n = (Node (3) ((node_a (n))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n)))))) (PreH20 : ((node_tag (n)) = 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t2 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (rc_capacity 1 M s t1 t2 )) (PreH29 : (retval <> 0)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr_out tr_out ) ”
  &&  “ (rc_capacity 2 M_post s t1 retval_2 ) ”
  &&  “ (node_at M_post t2 n ) ”
  &&  “ (node_at M_post t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_5 := atype_unify1_partial_solve_wit_5_pure -> atype_unify1_partial_solve_wit_5_aux.

Definition atype_unify1_partial_solve_wit_6_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t2 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 = 0)) (PreH8 : (unify_rel tr1 tr_out s s_post )) (PreH9 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH10 : (rc_valid M_post_2 )) (PreH11 : (rc_preserves M_post M_post_2 )) (PreH12 : (rc_reservations_same M_post M_post_2 )) (PreH13 : (node_at M_post t2 n )) (PreH14 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (store_type M_post t2 tr2 )) (PreH16 : (store_type M_post t1 tr1 )) (PreH17 : (store_type M_post retval tr )) (PreH18 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH19 : (rc_valid M_post )) (PreH20 : (rc_preserves M M_post )) (PreH21 : (store_type M_post retval_2 tr_out )) (PreH22 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH23 : (retain_rel M retval_2 M_post )) (PreH24 : (retval <> 0)) (PreH25 : (solution_at s (node_a (n)) tr )) (PreH26 : (store_type M retval tr )) (PreH27 : ((node_a (n)) < 100)) (PreH28 : (0 <= (node_a (n)))) (PreH29 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH30 : (n = (Node (3) ((node_a (n))) (0)))) (PreH31 : (tr2 = (TVar ((node_a (n)))))) (PreH32 : ((node_tag (n)) = 3)) (PreH33 : ((node_tag (n)) <= 3)) (PreH34 : (0 <= (node_tag (n)))) (PreH35 : (node_at M t2 n )) (PreH36 : (rc_valid M )) (PreH37 : (store_type M t1 tr1 )) (PreH38 : (store_type M t2 tr2 )) (PreH39 : (repr_rel_node s tr1 tr1 )) (PreH40 : (rc_capacity 1 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr1 tr_out s s_post )) (PreH11 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t2 n )) (PreH16 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr2 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t2 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (repr_rel_node s tr1 tr1 )) (PreH42 : (rc_capacity 1 M s t1 t2 )) (PreH43 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (retval_2 <> 0) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
).

Definition atype_unify1_partial_solve_wit_6_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr1 tr_out s s_post )) (PreH11 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t2 n )) (PreH16 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr2 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t2 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (repr_rel_node s tr1 tr1 )) (PreH42 : (rc_capacity 1 M s t1 t2 )) (PreH43 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (retval_2 <> 0) ”
.

Definition atype_unify1_partial_solve_wit_6_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 = 0)) (PreH10 : (unify_rel tr1 tr_out s s_post )) (PreH11 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (node_at M_post t2 n )) (PreH16 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post retval tr )) (PreH20 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (store_type M_post retval_2 tr_out )) (PreH24 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH25 : (retain_rel M retval_2 M_post )) (PreH26 : (retval <> 0)) (PreH27 : (solution_at s (node_a (n)) tr )) (PreH28 : (store_type M retval tr )) (PreH29 : ((node_a (n)) < 100)) (PreH30 : (0 <= (node_a (n)))) (PreH31 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH32 : (n = (Node (3) ((node_a (n))) (0)))) (PreH33 : (tr2 = (TVar ((node_a (n)))))) (PreH34 : ((node_tag (n)) = 3)) (PreH35 : ((node_tag (n)) <= 3)) (PreH36 : (0 <= (node_tag (n)))) (PreH37 : (node_at M t2 n )) (PreH38 : (rc_valid M )) (PreH39 : (store_type M t1 tr1 )) (PreH40 : (store_type M t2 tr2 )) (PreH41 : (repr_rel_node s tr1 tr1 )) (PreH42 : (rc_capacity 1 M s t1 t2 )) (PreH43 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
.

Definition atype_unify1_partial_solve_wit_6_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t2 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 = 0)) (PreH8 : (unify_rel tr1 tr_out s s_post )) (PreH9 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH10 : (rc_valid M_post_2 )) (PreH11 : (rc_preserves M_post M_post_2 )) (PreH12 : (rc_reservations_same M_post M_post_2 )) (PreH13 : (node_at M_post t2 n )) (PreH14 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (store_type M_post t2 tr2 )) (PreH16 : (store_type M_post t1 tr1 )) (PreH17 : (store_type M_post retval tr )) (PreH18 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH19 : (rc_valid M_post )) (PreH20 : (rc_preserves M M_post )) (PreH21 : (store_type M_post retval_2 tr_out )) (PreH22 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH23 : (retain_rel M retval_2 M_post )) (PreH24 : (retval <> 0)) (PreH25 : (solution_at s (node_a (n)) tr )) (PreH26 : (store_type M retval tr )) (PreH27 : ((node_a (n)) < 100)) (PreH28 : (0 <= (node_a (n)))) (PreH29 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH30 : (n = (Node (3) ((node_a (n))) (0)))) (PreH31 : (tr2 = (TVar ((node_a (n)))))) (PreH32 : ((node_tag (n)) = 3)) (PreH33 : ((node_tag (n)) <= 3)) (PreH34 : (0 <= (node_tag (n)))) (PreH35 : (node_at M t2 n )) (PreH36 : (rc_valid M )) (PreH37 : (store_type M t1 tr1 )) (PreH38 : (store_type M t2 tr2 )) (PreH39 : (repr_rel_node s tr1 tr1 )) (PreH40 : (rc_capacity 1 M s t1 t2 )) (PreH41 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  “ (retval_2 <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (node_at M_post_2 t2 n ) ”
  &&  “ (store_type M_post_2 retval_2 tr_out ) ”
  &&  “ (store_type M_post_2 retval tr ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ (unify_rel tr1 tr_out s s_post ) ”
  &&  “ (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M_post M_post_2 ) ”
  &&  “ (rc_reservations_same M_post M_post_2 ) ”
  &&  “ (node_at M_post t2 n ) ”
  &&  “ (node_at M_post t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
.

Definition atype_unify1_partial_solve_wit_6 := atype_unify1_partial_solve_wit_6_pure -> atype_unify1_partial_solve_wit_6_aux.

Definition atype_unify1_partial_solve_wit_7_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t2 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (node_at M_post t2 n )) (PreH13 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post retval tr )) (PreH17 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH18 : (rc_valid M_post )) (PreH19 : (rc_preserves M M_post )) (PreH20 : (store_type M_post retval_2 tr_out )) (PreH21 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH22 : (retain_rel M retval_2 M_post )) (PreH23 : (retval <> 0)) (PreH24 : (solution_at s (node_a (n)) tr )) (PreH25 : (store_type M retval tr )) (PreH26 : ((node_a (n)) < 100)) (PreH27 : (0 <= (node_a (n)))) (PreH28 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH29 : (n = (Node (3) ((node_a (n))) (0)))) (PreH30 : (tr2 = (TVar ((node_a (n)))))) (PreH31 : ((node_tag (n)) = 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t2 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (repr_rel_node s tr1 tr1 )) (PreH39 : (rc_capacity 1 M s t1 t2 )) (PreH40 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (retval_2 <> 0) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t2 n )) (PreH15 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr2 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t2 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (repr_rel_node s tr1 tr1 )) (PreH41 : (rc_capacity 1 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (retval_2 <> 0) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
).

Definition atype_unify1_partial_solve_wit_7_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t2 n )) (PreH15 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr2 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t2 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (repr_rel_node s tr1 tr1 )) (PreH41 : (rc_capacity 1 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ (retval_2 <> 0) ”
.

Definition atype_unify1_partial_solve_wit_7_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (retval_3 <= INT_MAX)) (PreH2 : (retval_3 >= INT_MIN)) (PreH3 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (node_at M_post_2 t2 n )) (PreH5 : (store_type M_post_2 retval_2 tr_out )) (PreH6 : (store_type M_post_2 retval tr )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_3 <> 0)) (PreH10 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (node_at M_post t2 n )) (PreH15 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (store_type M_post t2 tr2 )) (PreH17 : (store_type M_post t1 tr1 )) (PreH18 : (store_type M_post retval tr )) (PreH19 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (store_type M_post retval_2 tr_out )) (PreH23 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH24 : (retain_rel M retval_2 M_post )) (PreH25 : (retval <> 0)) (PreH26 : (solution_at s (node_a (n)) tr )) (PreH27 : (store_type M retval tr )) (PreH28 : ((node_a (n)) < 100)) (PreH29 : (0 <= (node_a (n)))) (PreH30 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH31 : (n = (Node (3) ((node_a (n))) (0)))) (PreH32 : (tr2 = (TVar ((node_a (n)))))) (PreH33 : ((node_tag (n)) = 3)) (PreH34 : ((node_tag (n)) <= 3)) (PreH35 : (0 <= (node_tag (n)))) (PreH36 : (node_at M t2 n )) (PreH37 : (rc_valid M )) (PreH38 : (store_type M t1 tr1 )) (PreH39 : (store_type M t2 tr2 )) (PreH40 : (repr_rel_node s tr1 tr1 )) (PreH41 : (rc_capacity 1 M s t1 t2 )) (PreH42 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval_3)
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> retval_2)
|--
  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
.

Definition atype_unify1_partial_solve_wit_7_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (tr: TypeTree) (retval_2: Z) (M_post: RcState) (tr_out: TypeTree) (retval_3: Z) (M_post_2: RcState) (s_post: sol)  (PreH1 : (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) )) (PreH2 : (node_at M_post_2 t2 n )) (PreH3 : (store_type M_post_2 retval_2 tr_out )) (PreH4 : (store_type M_post_2 retval tr )) (PreH5 : (store_type M_post_2 t1 tr1 )) (PreH6 : (store_type M_post_2 t2 tr2 )) (PreH7 : (retval_3 <> 0)) (PreH8 : (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (node_at M_post t2 n )) (PreH13 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post retval tr )) (PreH17 : (repr_result M s (node_a (n)) retval_2 M_post )) (PreH18 : (rc_valid M_post )) (PreH19 : (rc_preserves M M_post )) (PreH20 : (store_type M_post retval_2 tr_out )) (PreH21 : (repr_rel_node s (TVar ((node_a (n)))) tr_out )) (PreH22 : (retain_rel M retval_2 M_post )) (PreH23 : (retval <> 0)) (PreH24 : (solution_at s (node_a (n)) tr )) (PreH25 : (store_type M retval tr )) (PreH26 : ((node_a (n)) < 100)) (PreH27 : (0 <= (node_a (n)))) (PreH28 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH29 : (n = (Node (3) ((node_a (n))) (0)))) (PreH30 : (tr2 = (TVar ((node_a (n)))))) (PreH31 : ((node_tag (n)) = 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t2 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (repr_rel_node s tr1 tr1 )) (PreH39 : (rc_capacity 1 M s t1 t2 )) (PreH40 : (retval <> 0)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
|--
  “ (retval_2 <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ ((rc_reserved (M_post_2) (retval_2)) > 0) ”
  &&  “ (node_at M_post_2 t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (node_at M_post_2 t2 n ) ”
  &&  “ (store_type M_post_2 retval_2 tr_out ) ”
  &&  “ (store_type M_post_2 retval tr ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (infer_result 2 M_post s t1 retval_2 retval_3 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M_post M_post_2 ) ”
  &&  “ (rc_reservations_same M_post M_post_2 ) ”
  &&  “ (node_at M_post t2 n ) ”
  &&  “ (node_at M_post t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post retval tr ) ”
  &&  “ (repr_result M s (node_a (n)) retval_2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post retval_2 tr_out ) ”
  &&  “ (repr_rel_node s (TVar ((node_a (n)))) tr_out ) ”
  &&  “ (retain_rel M retval_2 M_post ) ”
  &&  “ (retval <> 0) ”
  &&  “ (solution_at s (node_a (n)) tr ) ”
  &&  “ (store_type M retval tr ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval <> 0) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
.

Definition atype_unify1_partial_solve_wit_7 := atype_unify1_partial_solve_wit_7_pure -> atype_unify1_partial_solve_wit_7_aux.

Definition atype_unify1_partial_solve_wit_8_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr2 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t2 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M s t1 t2 )) (PreH19 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
).

Definition atype_unify1_partial_solve_wit_8_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr2 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t2 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M s t1 t2 )) (PreH19 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (repr_rel_node s tr2 tr2 ) ”
.

Definition atype_unify1_partial_solve_wit_8_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : ((node_a (n)) <= INT_MAX)) (PreH2 : ((node_a (n)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH5 : ((node_a (n)) < 100)) (PreH6 : (0 <= (node_a (n)))) (PreH7 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH8 : (n = (Node (3) ((node_a (n))) (0)))) (PreH9 : (tr2 = (TVar ((node_a (n)))))) (PreH10 : ((node_tag (n)) = 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t2 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M s t1 t2 )) (PreH19 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
  **  ((( &( "tp" ) )) # Ptr  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 2 M s t1 t2 ) ”
.

Definition atype_unify1_partial_solve_wit_8_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t2 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (rc_capacity 1 M s t1 t2 )) (PreH17 : (retval = 0)),
  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n))) (0)))) )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  “ forall (tr : TypeTree), ~((solution_at s (node_a (n)) tr )) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_8 := atype_unify1_partial_solve_wit_8_pure -> atype_unify1_partial_solve_wit_8_aux.

Definition atype_unify1_partial_solve_wit_9_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t2 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t2 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (repr_rel_node s tr1 tr1 )) (PreH11 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
).

Definition atype_unify1_partial_solve_wit_9_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t2 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (repr_rel_node s tr1 tr1 )) (PreH11 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (repr_rel_node s tr2 tr2 ) ”
.

Definition atype_unify1_partial_solve_wit_9_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t2 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (repr_rel_node s tr1 tr1 )) (PreH11 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 2 M s t1 t2 ) ”
.

Definition atype_unify1_partial_solve_wit_9_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t2 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (rc_capacity 1 M s t1 t2 )),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t2 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (rc_capacity 1 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify1_partial_solve_wit_9 := atype_unify1_partial_solve_wit_9_pure -> atype_unify1_partial_solve_wit_9_aux.

(*----- Function atype_unify2 -----*)

Definition atype_unify2_safety_wit_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z)  (PreH1 : (rc_valid M )) (PreH2 : (store_type M t1 tr1 )) (PreH3 : (store_type M t2 tr2 )) (PreH4 : (repr_rel_node s tr1 tr1 )) (PreH5 : (repr_rel_node s tr2 tr2 )) (PreH6 : (rc_capacity 2 M s t1 t2 )),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((False \/ (True /\ (t1 = t2))) \/ (True /\ (t1 <> t2))) ”
.

Definition atype_unify2_safety_wit_2_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= 3)) (PreH2 : (0 <= (node_tag (n)))) (PreH3 : (node_at M t1 n )) (PreH4 : (rc_valid M )) (PreH5 : (store_type M t1 tr1 )) (PreH6 : (store_type M t2 tr2 )) (PreH7 : (repr_rel_node s tr1 tr1 )) (PreH8 : (repr_rel_node s tr2 tr2 )) (PreH9 : (rc_capacity 2 M s t1 t2 )) (PreH10 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify2_safety_wit_3_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <= 3)) (PreH2 : (0 <= (node_tag (n)))) (PreH3 : (node_at M t1 n )) (PreH4 : (rc_valid M )) (PreH5 : (store_type M t1 tr1 )) (PreH6 : (store_type M t2 tr2 )) (PreH7 : (repr_rel_node s tr1 tr1 )) (PreH8 : (repr_rel_node s tr2 tr2 )) (PreH9 : (rc_capacity 2 M s t1 t2 )) (PreH10 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify2_safety_wit_4_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_5_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_6_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_7_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_8_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition atype_unify2_safety_wit_9_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition atype_unify2_safety_wit_10_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 = t2)) (PreH34 : (retval = 0)),
  (store_world (rc_publish (M_post) (t2)) )
  **  (store_solution (rc_publish (M_post) (t2)) ( &( "res" ) ) (sol_update (s) ((node_a (n))) (tr2)) )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_11_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 <> t2)) (PreH34 : (retval = 0)),
  (store_world (rc_publish (M_post) (t2)) )
  **  (store_solution (rc_publish (M_post) (t2)) ( &( "res" ) ) (sol_update (s) ((node_a (n))) (tr2)) )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_12_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (repr_rel_node s tr2 tr2 )) (PreH10 : (rc_capacity 2 M s t1 t2 )) (PreH11 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify2_safety_wit_13_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n_2)) <= 3)) (PreH2 : (0 <= (node_tag (n_2)))) (PreH3 : (node_at M t2 n_2 )) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <= 3)) (PreH6 : (0 <= (node_tag (n)))) (PreH7 : (node_at M t1 n )) (PreH8 : (rc_valid M )) (PreH9 : (store_type M t1 tr1 )) (PreH10 : (store_type M t2 tr2 )) (PreH11 : (repr_rel_node s tr1 tr1 )) (PreH12 : (repr_rel_node s tr2 tr2 )) (PreH13 : (rc_capacity 2 M s t1 t2 )) (PreH14 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition atype_unify2_safety_wit_14_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 3)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <= 3)) (PreH4 : (0 <= (node_tag (n)))) (PreH5 : (node_at M t1 n )) (PreH6 : (rc_valid M )) (PreH7 : (store_type M t1 tr1 )) (PreH8 : (store_type M t2 tr2 )) (PreH9 : (repr_rel_node s tr1 tr1 )) (PreH10 : (repr_rel_node s tr2 tr2 )) (PreH11 : (rc_capacity 2 M s t1 t2 )) (PreH12 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ False ”
.

Definition atype_unify2_safety_wit_15_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_16_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval <> 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_17_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition atype_unify2_safety_wit_18_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t1)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t1)) t2 n_2 )) (PreH3 : (node_at (rc_publish (M_post) (t1)) t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type (rc_publish (M_post) (t1)) t2 tr2 )) (PreH5 : (store_type (rc_publish (M_post) (t1)) t1 tr1 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (rc_valid (rc_publish (M_post) (t1)) )) (PreH8 : (rc_preserves M (rc_publish (M_post) (t1)) )) (PreH9 : (rc_reservations_same M (rc_publish (M_post) (t1)) )) (PreH10 : (node_at M_post t1 n )) (PreH11 : (node_at M_post t2 n_2 )) (PreH12 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (retain_rel M t1 M_post )) (PreH16 : (rc_valid M_post )) (PreH17 : (rc_preserves M M_post )) (PreH18 : (retval = 0)) (PreH19 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH20 : ((node_a (n_2)) < 100)) (PreH21 : (0 <= (node_a (n_2)))) (PreH22 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH23 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH24 : (tr2 = (TVar ((node_a (n_2)))))) (PreH25 : ((node_tag (n_2)) = 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)) (PreH40 : (retval = 0)),
  (store_world (rc_publish (M_post) (t1)) )
  **  (store_solution (rc_publish (M_post) (t1)) ( &( "res" ) ) (sol_update (s) ((node_a (n_2))) (tr1)) )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_19_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition atype_unify2_safety_wit_20_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) = (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition atype_unify2_safety_wit_21_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <= 3)) (PreH4 : (0 <= (node_tag (n)))) (PreH5 : (node_at M t1 n )) (PreH6 : (rc_valid M )) (PreH7 : (store_type M t1 tr1 )) (PreH8 : (store_type M t2 tr2 )) (PreH9 : (repr_rel_node s tr1 tr1 )) (PreH10 : (repr_rel_node s tr2 tr2 )) (PreH11 : (rc_capacity 2 M s t1 t2 )) (PreH12 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition atype_unify2_safety_wit_22_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (store_type M_post (node_a (n_2)) a_2 )) (PreH8 : (store_type M_post (node_b (n_2)) b_2 )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a_2 s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TArrow (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TArrow (a) (b)))) (PreH21 : ((node_tag (n)) = 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M t1 n )) (PreH31 : (rc_valid M )) (PreH32 : (store_type M t1 tr1 )) (PreH33 : (store_type M t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M s t1 t2 )) (PreH37 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_23_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (store_type M_post (node_a (n_2)) a_2 )) (PreH8 : (store_type M_post (node_b (n_2)) b_2 )) (PreH9 : (retval <> 0)) (PreH10 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M M_post )) (PreH13 : (rc_reservations_same M M_post )) (PreH14 : (store_type M (node_b (n_2)) b_2 )) (PreH15 : (store_type M (node_a (n_2)) a_2 )) (PreH16 : (tr2 = (TArrow (a_2) (b_2)))) (PreH17 : (store_type M (node_b (n)) b )) (PreH18 : (store_type M (node_a (n)) a )) (PreH19 : (tr1 = (TArrow (a) (b)))) (PreH20 : ((node_tag (n)) = 1)) (PreH21 : ((node_tag (n)) = (node_tag (n_2)))) (PreH22 : ((node_tag (n_2)) <> 3)) (PreH23 : ((node_tag (n_2)) <= 3)) (PreH24 : (0 <= (node_tag (n_2)))) (PreH25 : (node_at M t2 n_2 )) (PreH26 : ((node_tag (n)) <> 3)) (PreH27 : ((node_tag (n)) <= 3)) (PreH28 : (0 <= (node_tag (n)))) (PreH29 : (node_at M t1 n )) (PreH30 : (rc_valid M )) (PreH31 : (store_type M t1 tr1 )) (PreH32 : (store_type M t2 tr2 )) (PreH33 : (repr_rel_node s tr1 tr1 )) (PreH34 : (repr_rel_node s tr2 tr2 )) (PreH35 : (rc_capacity 2 M s t1 t2 )) (PreH36 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_24_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (store_type M_post (node_a (n)) a )) (PreH5 : (store_type M_post (node_b (n)) b )) (PreH6 : (retval = 0)) (PreH7 : (unify_rel a a s s_post )) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TArrow (a) (b)))) (PreH15 : ((node_tag (n)) = 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_25_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (store_type M_post (node_a (n)) a )) (PreH5 : (store_type M_post (node_b (n)) b )) (PreH6 : (retval <> 0)) (PreH7 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (store_type M (node_b (n)) b )) (PreH12 : (store_type M (node_a (n)) a )) (PreH13 : (tr1 = (TArrow (a) (b)))) (PreH14 : ((node_tag (n)) = 1)) (PreH15 : ((node_tag (n)) <> 3)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <= 3)) (PreH18 : (0 <= (node_tag (n)))) (PreH19 : (node_at M t1 n )) (PreH20 : (rc_valid M )) (PreH21 : (store_type M t1 tr1 )) (PreH22 : (store_type M t2 tr2 )) (PreH23 : (repr_rel_node s tr1 tr1 )) (PreH24 : (repr_rel_node s tr2 tr2 )) (PreH25 : (rc_capacity 2 M s t1 t2 )) (PreH26 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_26_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TArrow (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TArrow (a) (b)))) (PreH22 : ((node_tag (n)) = 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_27_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TArrow (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TArrow (a) (b)))) (PreH21 : ((node_tag (n)) = 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M t1 n )) (PreH31 : (rc_valid M )) (PreH32 : (store_type M t1 tr1 )) (PreH33 : (store_type M t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M s t1 t2 )) (PreH37 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_28_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TArrow (a) (b)))) (PreH16 : ((node_tag (n)) = 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_29_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TArrow (a) (b)))) (PreH15 : ((node_tag (n)) = 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_30_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 1)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t1 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (repr_rel_node s tr1 tr1 )) (PreH11 : (repr_rel_node s tr2 tr2 )) (PreH12 : (rc_capacity 2 M s t1 t2 )) (PreH13 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition atype_unify2_safety_wit_31_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) <> 1)) (PreH2 : ((node_tag (n)) = (node_tag (n_2)))) (PreH3 : ((node_tag (n_2)) <> 3)) (PreH4 : ((node_tag (n_2)) <= 3)) (PreH5 : (0 <= (node_tag (n_2)))) (PreH6 : (node_at M t2 n_2 )) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition atype_unify2_safety_wit_32_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (store_type M_post (node_a (n)) a )) (PreH5 : (store_type M_post (node_b (n)) b )) (PreH6 : (retval = 0)) (PreH7 : (unify_rel a a s s_post )) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TApply (a) (b)))) (PreH15 : ((node_tag (n)) = 2)) (PreH16 : ((node_tag (n)) <> 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_33_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (store_type M_post (node_a (n)) a )) (PreH5 : (store_type M_post (node_b (n)) b )) (PreH6 : (retval <> 0)) (PreH7 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M M_post )) (PreH10 : (rc_reservations_same M M_post )) (PreH11 : (store_type M (node_b (n)) b )) (PreH12 : (store_type M (node_a (n)) a )) (PreH13 : (tr1 = (TApply (a) (b)))) (PreH14 : ((node_tag (n)) = 2)) (PreH15 : ((node_tag (n)) <> 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_34_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (store_type M_post (node_a (n_2)) a_2 )) (PreH8 : (store_type M_post (node_b (n_2)) b_2 )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a_2 s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TApply (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TApply (a) (b)))) (PreH21 : ((node_tag (n)) = 2)) (PreH22 : ((node_tag (n)) <> 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_35_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (store_type M_post (node_a (n_2)) a_2 )) (PreH8 : (store_type M_post (node_b (n_2)) b_2 )) (PreH9 : (retval <> 0)) (PreH10 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M M_post )) (PreH13 : (rc_reservations_same M M_post )) (PreH14 : (store_type M (node_b (n_2)) b_2 )) (PreH15 : (store_type M (node_a (n_2)) a_2 )) (PreH16 : (tr2 = (TApply (a_2) (b_2)))) (PreH17 : (store_type M (node_b (n)) b )) (PreH18 : (store_type M (node_a (n)) a )) (PreH19 : (tr1 = (TApply (a) (b)))) (PreH20 : ((node_tag (n)) = 2)) (PreH21 : ((node_tag (n)) <> 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M t1 n )) (PreH31 : (rc_valid M )) (PreH32 : (store_type M t1 tr1 )) (PreH33 : (store_type M t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M s t1 t2 )) (PreH37 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_36_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TApply (a) (b)))) (PreH16 : ((node_tag (n)) = 2)) (PreH17 : ((node_tag (n)) <> 1)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_37_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TApply (a) (b)))) (PreH15 : ((node_tag (n)) = 2)) (PreH16 : ((node_tag (n)) <> 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_38_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TApply (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TApply (a) (b)))) (PreH22 : ((node_tag (n)) = 2)) (PreH23 : ((node_tag (n)) <> 1)) (PreH24 : ((node_tag (n)) = (node_tag (n_2)))) (PreH25 : ((node_tag (n_2)) <> 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_39_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TApply (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TApply (a) (b)))) (PreH21 : ((node_tag (n)) = 2)) (PreH22 : ((node_tag (n)) <> 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ False ”
.

Definition atype_unify2_safety_wit_40_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M t1 n )) (PreH9 : (rc_valid M )) (PreH10 : (store_type M t1 tr1 )) (PreH11 : (store_type M t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M s t1 t2 )) (PreH15 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_41_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition atype_unify2_safety_wit_42_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition atype_unify2_entail_wit_1_1_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval = 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify2_entail_wit_1_1_same_node_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval = 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify2_entail_wit_1_2_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  (“ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  ||
  (EX (n_2: TypeNode) ,
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr2 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t1 n_2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
.

Definition atype_unify2_entail_wit_1_3_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval = 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify2_entail_wit_1_3_distinct_nodes_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval = 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify2_entail_wit_1_4_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  (EX (n_2: TypeNode) ,
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr2 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t1 n_2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  ||
  (“ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
.

Definition atype_unify2_entail_wit_2_1_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  (“ (retval <> 0) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  ||
  (EX (n_2: TypeNode) ,
  “ (retval <> 0) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t1 n_2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
.

Definition atype_unify2_entail_wit_2_2_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval <> 0) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify2_entail_wit_2_2_same_node_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify2_entail_wit_2_3_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  (EX (n_2: TypeNode) ,
  “ (retval <> 0) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t1 n_2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  ||
  (“ (retval <> 0) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
.

Definition atype_unify2_entail_wit_2_4_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval <> 0) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n))) (0)) = n) ”
  &&  emp
).

Definition atype_unify2_entail_wit_2_4_distinct_nodes_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  ((Node (3) ((node_a (n))) (0)) = n)
.

Definition atype_unify2_entail_wit_3_1_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr1 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n_2))) (0)) = n_2) ”
  &&  emp
).

Definition atype_unify2_entail_wit_3_1_distinct_nodes_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((Node (3) ((node_a (n_2))) (0)) = n_2)
.

Definition atype_unify2_entail_wit_3_2_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr1 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_entail_wit_4_1_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval <> 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval <> 0) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_entail_wit_4_2_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (retval <> 0) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval <> 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  TT && emp 
|--
  “ ((Node (3) ((node_a (n_2))) (0)) = n_2) ”
  &&  emp
).

Definition atype_unify2_entail_wit_4_2_distinct_nodes_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  ((Node (3) ((node_a (n_2))) (0)) = n_2)
.

Definition atype_unify2_return_wit_1_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 2 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 2 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_2_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M t1 n )) (PreH9 : (rc_valid M )) (PreH10 : (store_type M t1 tr1 )) (PreH11 : (store_type M t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M s t1 t2 )) (PreH15 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (0 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M t1 n )) (PreH9 : (rc_valid M )) (PreH10 : (store_type M t1 tr1 )) (PreH11 : (store_type M t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M s t1 t2 )) (PreH15 : (t1 = t2)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (unify_rel tr1 tr2 s s ) ”
  &&  “ (infer_result 2 M s t2 t2 0 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_3_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (0 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (unify_rel tr1 tr2 s s ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_4_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel b b s_post s_post_2 )) (PreH8 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_post t1 n )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post (node_a (n)) a )) (PreH17 : (store_type M_post (node_b (n)) b )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel a a s s_post )) (PreH20 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (rc_reservations_same M M_post )) (PreH24 : (store_type M (node_b (n)) b )) (PreH25 : (store_type M (node_a (n)) a )) (PreH26 : (tr1 = (TApply (a) (b)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M t1 n )) (PreH34 : (rc_valid M )) (PreH35 : (store_type M t1 tr1 )) (PreH36 : (store_type M t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M s t1 t2 )) (PreH40 : (t1 = t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_3 ) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel b b s_post s_post_2 )) (PreH8 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_post t1 n )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post (node_a (n)) a )) (PreH17 : (store_type M_post (node_b (n)) b )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel a a s s_post )) (PreH20 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (rc_reservations_same M M_post )) (PreH24 : (store_type M (node_b (n)) b )) (PreH25 : (store_type M (node_a (n)) a )) (PreH26 : (tr1 = (TApply (a) (b)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M t1 n )) (PreH34 : (rc_valid M )) (PreH35 : (store_type M t1 tr1 )) (PreH36 : (store_type M t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M s t1 t2 )) (PreH40 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (unify_rel (TApply (a) (b)) tr2 s s_post_2 ) ”
  &&  “ (infer_result 2 M s t2 t2 0 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_5_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH8 : (rc_valid M_post_2 )) (PreH9 : (rc_preserves M_post M_post_2 )) (PreH10 : (rc_reservations_same M_post M_post_2 )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_post t1 n )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (store_type M_post (node_a (n)) a )) (PreH16 : (store_type M_post (node_b (n)) b )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel a a s s_post )) (PreH19 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (rc_reservations_same M M_post )) (PreH23 : (store_type M (node_b (n)) b )) (PreH24 : (store_type M (node_a (n)) a )) (PreH25 : (tr1 = (TApply (a) (b)))) (PreH26 : ((node_tag (n)) = 2)) (PreH27 : ((node_tag (n)) <> 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 = t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH8 : (rc_valid M_post_2 )) (PreH9 : (rc_preserves M_post M_post_2 )) (PreH10 : (rc_reservations_same M_post M_post_2 )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_post t1 n )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (store_type M_post (node_a (n)) a )) (PreH16 : (store_type M_post (node_b (n)) b )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel a a s s_post )) (PreH19 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (rc_reservations_same M M_post )) (PreH23 : (store_type M (node_b (n)) b )) (PreH24 : (store_type M (node_a (n)) a )) (PreH25 : (tr1 = (TApply (a) (b)))) (PreH26 : ((node_tag (n)) = 2)) (PreH27 : ((node_tag (n)) <> 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (infer_result 2 M s t2 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_6_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel b b_2 s_post s_post_2 )) (PreH11 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_post t1 n )) (PreH17 : (node_at M_post t2 n_2 )) (PreH18 : (store_type M_post t2 tr2 )) (PreH19 : (store_type M_post t1 tr1 )) (PreH20 : (store_type M_post (node_a (n)) a )) (PreH21 : (store_type M_post (node_b (n)) b )) (PreH22 : (store_type M_post (node_a (n_2)) a_2 )) (PreH23 : (store_type M_post (node_b (n_2)) b_2 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel a a_2 s s_post )) (PreH26 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH27 : (rc_valid M_post )) (PreH28 : (rc_preserves M M_post )) (PreH29 : (rc_reservations_same M M_post )) (PreH30 : (store_type M (node_b (n_2)) b_2 )) (PreH31 : (store_type M (node_a (n_2)) a_2 )) (PreH32 : (tr2 = (TApply (a_2) (b_2)))) (PreH33 : (store_type M (node_b (n)) b )) (PreH34 : (store_type M (node_a (n)) a )) (PreH35 : (tr1 = (TApply (a) (b)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M t1 n )) (PreH47 : (rc_valid M )) (PreH48 : (store_type M t1 tr1 )) (PreH49 : (store_type M t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M s t1 t2 )) (PreH53 : (t1 <> t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_3 ) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel b b_2 s_post s_post_2 )) (PreH11 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_post t1 n )) (PreH17 : (node_at M_post t2 n_2 )) (PreH18 : (store_type M_post t2 tr2 )) (PreH19 : (store_type M_post t1 tr1 )) (PreH20 : (store_type M_post (node_a (n)) a )) (PreH21 : (store_type M_post (node_b (n)) b )) (PreH22 : (store_type M_post (node_a (n_2)) a_2 )) (PreH23 : (store_type M_post (node_b (n_2)) b_2 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel a a_2 s s_post )) (PreH26 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH27 : (rc_valid M_post )) (PreH28 : (rc_preserves M M_post )) (PreH29 : (rc_reservations_same M M_post )) (PreH30 : (store_type M (node_b (n_2)) b_2 )) (PreH31 : (store_type M (node_a (n_2)) a_2 )) (PreH32 : (tr2 = (TApply (a_2) (b_2)))) (PreH33 : (store_type M (node_b (n)) b )) (PreH34 : (store_type M (node_a (n)) a )) (PreH35 : (tr1 = (TApply (a) (b)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M t1 n )) (PreH47 : (rc_valid M )) (PreH48 : (store_type M t1 tr1 )) (PreH49 : (store_type M t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M s t1 t2 )) (PreH53 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (unify_rel (TApply (a) (b)) (TApply (a_2) (b_2)) s s_post_2 ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_7_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t2 n_2 )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post (node_a (n)) a )) (PreH20 : (store_type M_post (node_b (n)) b )) (PreH21 : (store_type M_post (node_a (n_2)) a_2 )) (PreH22 : (store_type M_post (node_b (n_2)) b_2 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel a a_2 s s_post )) (PreH25 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH26 : (rc_valid M_post )) (PreH27 : (rc_preserves M M_post )) (PreH28 : (rc_reservations_same M M_post )) (PreH29 : (store_type M (node_b (n_2)) b_2 )) (PreH30 : (store_type M (node_a (n_2)) a_2 )) (PreH31 : (tr2 = (TApply (a_2) (b_2)))) (PreH32 : (store_type M (node_b (n)) b )) (PreH33 : (store_type M (node_a (n)) a )) (PreH34 : (tr1 = (TApply (a) (b)))) (PreH35 : ((node_tag (n)) = 2)) (PreH36 : ((node_tag (n)) <> 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M t1 n )) (PreH46 : (rc_valid M )) (PreH47 : (store_type M t1 tr1 )) (PreH48 : (store_type M t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M s t1 t2 )) (PreH52 : (t1 <> t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t2 n_2 )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post (node_a (n)) a )) (PreH20 : (store_type M_post (node_b (n)) b )) (PreH21 : (store_type M_post (node_a (n_2)) a_2 )) (PreH22 : (store_type M_post (node_b (n_2)) b_2 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel a a_2 s s_post )) (PreH25 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH26 : (rc_valid M_post )) (PreH27 : (rc_preserves M M_post )) (PreH28 : (rc_reservations_same M M_post )) (PreH29 : (store_type M (node_b (n_2)) b_2 )) (PreH30 : (store_type M (node_a (n_2)) a_2 )) (PreH31 : (tr2 = (TApply (a_2) (b_2)))) (PreH32 : (store_type M (node_b (n)) b )) (PreH33 : (store_type M (node_a (n)) a )) (PreH34 : (tr1 = (TApply (a) (b)))) (PreH35 : ((node_tag (n)) = 2)) (PreH36 : ((node_tag (n)) <> 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M t1 n )) (PreH46 : (rc_valid M )) (PreH47 : (store_type M t1 tr1 )) (PreH48 : (store_type M t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M s t1 t2 )) (PreH52 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (infer_result 2 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_8_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TApply (a) (b)))) (PreH15 : ((node_tag (n)) = 2)) (PreH16 : ((node_tag (n)) <> 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TApply (a) (b)))) (PreH15 : ((node_tag (n)) = 2)) (PreH16 : ((node_tag (n)) <> 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 2 M s t2 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify2_return_wit_9_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TApply (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TApply (a) (b)))) (PreH21 : ((node_tag (n)) = 2)) (PreH22 : ((node_tag (n)) <> 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TApply (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TApply (a) (b)))) (PreH21 : ((node_tag (n)) = 2)) (PreH22 : ((node_tag (n)) <> 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 2 M s t1 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify2_return_wit_10_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel b b_2 s_post s_post_2 )) (PreH11 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_post t1 n )) (PreH17 : (node_at M_post t2 n_2 )) (PreH18 : (store_type M_post t2 tr2 )) (PreH19 : (store_type M_post t1 tr1 )) (PreH20 : (store_type M_post (node_a (n)) a )) (PreH21 : (store_type M_post (node_b (n)) b )) (PreH22 : (store_type M_post (node_a (n_2)) a_2 )) (PreH23 : (store_type M_post (node_b (n_2)) b_2 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel a a_2 s s_post )) (PreH26 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH27 : (rc_valid M_post )) (PreH28 : (rc_preserves M M_post )) (PreH29 : (rc_reservations_same M M_post )) (PreH30 : (store_type M (node_b (n_2)) b_2 )) (PreH31 : (store_type M (node_a (n_2)) a_2 )) (PreH32 : (tr2 = (TArrow (a_2) (b_2)))) (PreH33 : (store_type M (node_b (n)) b )) (PreH34 : (store_type M (node_a (n)) a )) (PreH35 : (tr1 = (TArrow (a) (b)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M t1 n )) (PreH46 : (rc_valid M )) (PreH47 : (store_type M t1 tr1 )) (PreH48 : (store_type M t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M s t1 t2 )) (PreH52 : (t1 <> t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_3 ) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel b b_2 s_post s_post_2 )) (PreH11 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH12 : (rc_valid M_post_2 )) (PreH13 : (rc_preserves M_post M_post_2 )) (PreH14 : (rc_reservations_same M_post M_post_2 )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_post t1 n )) (PreH17 : (node_at M_post t2 n_2 )) (PreH18 : (store_type M_post t2 tr2 )) (PreH19 : (store_type M_post t1 tr1 )) (PreH20 : (store_type M_post (node_a (n)) a )) (PreH21 : (store_type M_post (node_b (n)) b )) (PreH22 : (store_type M_post (node_a (n_2)) a_2 )) (PreH23 : (store_type M_post (node_b (n_2)) b_2 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel a a_2 s s_post )) (PreH26 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH27 : (rc_valid M_post )) (PreH28 : (rc_preserves M M_post )) (PreH29 : (rc_reservations_same M M_post )) (PreH30 : (store_type M (node_b (n_2)) b_2 )) (PreH31 : (store_type M (node_a (n_2)) a_2 )) (PreH32 : (tr2 = (TArrow (a_2) (b_2)))) (PreH33 : (store_type M (node_b (n)) b )) (PreH34 : (store_type M (node_a (n)) a )) (PreH35 : (tr1 = (TArrow (a) (b)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M t1 n )) (PreH46 : (rc_valid M )) (PreH47 : (store_type M t1 tr1 )) (PreH48 : (store_type M t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M s t1 t2 )) (PreH52 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (unify_rel (TArrow (a) (b)) (TArrow (a_2) (b_2)) s s_post_2 ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_11_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t2 n_2 )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post (node_a (n)) a )) (PreH20 : (store_type M_post (node_b (n)) b )) (PreH21 : (store_type M_post (node_a (n_2)) a_2 )) (PreH22 : (store_type M_post (node_b (n_2)) b_2 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel a a_2 s s_post )) (PreH25 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH26 : (rc_valid M_post )) (PreH27 : (rc_preserves M M_post )) (PreH28 : (rc_reservations_same M M_post )) (PreH29 : (store_type M (node_b (n_2)) b_2 )) (PreH30 : (store_type M (node_a (n_2)) a_2 )) (PreH31 : (tr2 = (TArrow (a_2) (b_2)))) (PreH32 : (store_type M (node_b (n)) b )) (PreH33 : (store_type M (node_a (n)) a )) (PreH34 : (tr1 = (TArrow (a) (b)))) (PreH35 : ((node_tag (n)) = 1)) (PreH36 : ((node_tag (n)) = (node_tag (n_2)))) (PreH37 : ((node_tag (n_2)) <> 3)) (PreH38 : ((node_tag (n_2)) <= 3)) (PreH39 : (0 <= (node_tag (n_2)))) (PreH40 : (node_at M t2 n_2 )) (PreH41 : ((node_tag (n)) <> 3)) (PreH42 : ((node_tag (n)) <= 3)) (PreH43 : (0 <= (node_tag (n)))) (PreH44 : (node_at M t1 n )) (PreH45 : (rc_valid M )) (PreH46 : (store_type M t1 tr1 )) (PreH47 : (store_type M t2 tr2 )) (PreH48 : (repr_rel_node s tr1 tr1 )) (PreH49 : (repr_rel_node s tr2 tr2 )) (PreH50 : (rc_capacity 2 M s t1 t2 )) (PreH51 : (t1 <> t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t2 n_2 )) (PreH2 : (node_at M_post_2 t1 n )) (PreH3 : (store_type M_post_2 (node_b (n_2)) b_2 )) (PreH4 : (store_type M_post_2 (node_a (n_2)) a_2 )) (PreH5 : (store_type M_post_2 (node_b (n)) b )) (PreH6 : (store_type M_post_2 (node_a (n)) a )) (PreH7 : (store_type M_post_2 t1 tr1 )) (PreH8 : (store_type M_post_2 t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n_2)) retval_2 M_post_2 s_post_2 )) (PreH11 : (rc_valid M_post_2 )) (PreH12 : (rc_preserves M_post M_post_2 )) (PreH13 : (rc_reservations_same M_post M_post_2 )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_post t1 n )) (PreH16 : (node_at M_post t2 n_2 )) (PreH17 : (store_type M_post t2 tr2 )) (PreH18 : (store_type M_post t1 tr1 )) (PreH19 : (store_type M_post (node_a (n)) a )) (PreH20 : (store_type M_post (node_b (n)) b )) (PreH21 : (store_type M_post (node_a (n_2)) a_2 )) (PreH22 : (store_type M_post (node_b (n_2)) b_2 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel a a_2 s s_post )) (PreH25 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH26 : (rc_valid M_post )) (PreH27 : (rc_preserves M M_post )) (PreH28 : (rc_reservations_same M M_post )) (PreH29 : (store_type M (node_b (n_2)) b_2 )) (PreH30 : (store_type M (node_a (n_2)) a_2 )) (PreH31 : (tr2 = (TArrow (a_2) (b_2)))) (PreH32 : (store_type M (node_b (n)) b )) (PreH33 : (store_type M (node_a (n)) a )) (PreH34 : (tr1 = (TArrow (a) (b)))) (PreH35 : ((node_tag (n)) = 1)) (PreH36 : ((node_tag (n)) = (node_tag (n_2)))) (PreH37 : ((node_tag (n_2)) <> 3)) (PreH38 : ((node_tag (n_2)) <= 3)) (PreH39 : (0 <= (node_tag (n_2)))) (PreH40 : (node_at M t2 n_2 )) (PreH41 : ((node_tag (n)) <> 3)) (PreH42 : ((node_tag (n)) <= 3)) (PreH43 : (0 <= (node_tag (n)))) (PreH44 : (node_at M t1 n )) (PreH45 : (rc_valid M )) (PreH46 : (store_type M t1 tr1 )) (PreH47 : (store_type M t2 tr2 )) (PreH48 : (repr_rel_node s tr1 tr1 )) (PreH49 : (repr_rel_node s tr2 tr2 )) (PreH50 : (rc_capacity 2 M s t1 t2 )) (PreH51 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (infer_result 2 M s t1 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_12_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel b b s_post s_post_2 )) (PreH8 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_post t1 n )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post (node_a (n)) a )) (PreH17 : (store_type M_post (node_b (n)) b )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel a a s s_post )) (PreH20 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (rc_reservations_same M M_post )) (PreH24 : (store_type M (node_b (n)) b )) (PreH25 : (store_type M (node_a (n)) a )) (PreH26 : (tr1 = (TArrow (a) (b)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 = t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post_3 ) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel b b s_post s_post_2 )) (PreH8 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH9 : (rc_valid M_post_2 )) (PreH10 : (rc_preserves M_post M_post_2 )) (PreH11 : (rc_reservations_same M_post M_post_2 )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_post t1 n )) (PreH14 : (store_type M_post t2 tr2 )) (PreH15 : (store_type M_post t1 tr1 )) (PreH16 : (store_type M_post (node_a (n)) a )) (PreH17 : (store_type M_post (node_b (n)) b )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel a a s s_post )) (PreH20 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH21 : (rc_valid M_post )) (PreH22 : (rc_preserves M M_post )) (PreH23 : (rc_reservations_same M M_post )) (PreH24 : (store_type M (node_b (n)) b )) (PreH25 : (store_type M (node_a (n)) a )) (PreH26 : (tr1 = (TArrow (a) (b)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (unify_rel (TArrow (a) (b)) tr2 s s_post_2 ) ”
  &&  “ (infer_result 2 M s t2 t2 0 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_13_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH8 : (rc_valid M_post_2 )) (PreH9 : (rc_preserves M_post M_post_2 )) (PreH10 : (rc_reservations_same M_post M_post_2 )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_post t1 n )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (store_type M_post (node_a (n)) a )) (PreH16 : (store_type M_post (node_b (n)) b )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel a a s s_post )) (PreH19 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (rc_reservations_same M M_post )) (PreH23 : (store_type M (node_b (n)) b )) (PreH24 : (store_type M (node_a (n)) a )) (PreH25 : (tr1 = (TArrow (a) (b)))) (PreH26 : ((node_tag (n)) = 1)) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 = t2)),
  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval_2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval_2 M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M M_post_3 ) ”
  &&  “ (rc_reservations_same M M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (M_post_2: RcState) (s_post_2: sol)  (PreH1 : (node_at M_post_2 t1 n )) (PreH2 : (store_type M_post_2 (node_b (n)) b )) (PreH3 : (store_type M_post_2 (node_a (n)) a )) (PreH4 : (store_type M_post_2 t1 tr1 )) (PreH5 : (store_type M_post_2 t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_post s_post (node_b (n)) (node_b (n)) retval_2 M_post_2 s_post_2 )) (PreH8 : (rc_valid M_post_2 )) (PreH9 : (rc_preserves M_post M_post_2 )) (PreH10 : (rc_reservations_same M_post M_post_2 )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_post t1 n )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (store_type M_post (node_a (n)) a )) (PreH16 : (store_type M_post (node_b (n)) b )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel a a s s_post )) (PreH19 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH20 : (rc_valid M_post )) (PreH21 : (rc_preserves M M_post )) (PreH22 : (rc_reservations_same M M_post )) (PreH23 : (store_type M (node_b (n)) b )) (PreH24 : (store_type M (node_a (n)) a )) (PreH25 : (tr1 = (TArrow (a) (b)))) (PreH26 : ((node_tag (n)) = 1)) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (infer_result 2 M s t2 t2 retval_2 M_post_2 s_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  emp
).

Definition atype_unify2_return_wit_14_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TArrow (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TArrow (a) (b)))) (PreH21 : ((node_tag (n)) = 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M t1 n )) (PreH31 : (rc_valid M )) (PreH32 : (store_type M t1 tr1 )) (PreH33 : (store_type M t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M s t1 t2 )) (PreH37 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n_2)) b_2 )) (PreH16 : (store_type M (node_a (n_2)) a_2 )) (PreH17 : (tr2 = (TArrow (a_2) (b_2)))) (PreH18 : (store_type M (node_b (n)) b )) (PreH19 : (store_type M (node_a (n)) a )) (PreH20 : (tr1 = (TArrow (a) (b)))) (PreH21 : ((node_tag (n)) = 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M t1 n )) (PreH31 : (rc_valid M )) (PreH32 : (store_type M t1 tr1 )) (PreH33 : (store_type M t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M s t1 t2 )) (PreH37 : (t1 <> t2)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 2 M s t1 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify2_return_wit_15_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TArrow (a) (b)))) (PreH15 : ((node_tag (n)) = 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M M_post )) (PreH11 : (rc_reservations_same M M_post )) (PreH12 : (store_type M (node_b (n)) b )) (PreH13 : (store_type M (node_a (n)) a )) (PreH14 : (tr1 = (TArrow (a) (b)))) (PreH15 : ((node_tag (n)) = 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 = t2)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (infer_result 2 M s t2 t2 retval M_post s_post ) ”
  &&  emp
).

Definition atype_unify2_return_wit_16_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 2 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 <> t2)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (2 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 2 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_17_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t1)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t1)) t2 n_2 )) (PreH3 : (node_at (rc_publish (M_post) (t1)) t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type (rc_publish (M_post) (t1)) t2 tr2 )) (PreH5 : (store_type (rc_publish (M_post) (t1)) t1 tr1 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (rc_valid (rc_publish (M_post) (t1)) )) (PreH8 : (rc_preserves M (rc_publish (M_post) (t1)) )) (PreH9 : (rc_reservations_same M (rc_publish (M_post) (t1)) )) (PreH10 : (node_at M_post t1 n )) (PreH11 : (node_at M_post t2 n_2 )) (PreH12 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (retain_rel M t1 M_post )) (PreH16 : (rc_valid M_post )) (PreH17 : (rc_preserves M M_post )) (PreH18 : (retval = 0)) (PreH19 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH20 : ((node_a (n_2)) < 100)) (PreH21 : (0 <= (node_a (n_2)))) (PreH22 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH23 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH24 : (tr2 = (TVar ((node_a (n_2)))))) (PreH25 : ((node_tag (n_2)) = 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)) (PreH40 : (retval = 0)),
  (store_world (rc_publish (M_post) (t1)) )
  **  (store_solution (rc_publish (M_post) (t1)) ( &( "res" ) ) (sol_update (s) ((node_a (n_2))) (tr1)) )
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (0 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t1)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t1)) t2 n_2 )) (PreH3 : (node_at (rc_publish (M_post) (t1)) t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type (rc_publish (M_post) (t1)) t2 tr2 )) (PreH5 : (store_type (rc_publish (M_post) (t1)) t1 tr1 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (rc_valid (rc_publish (M_post) (t1)) )) (PreH8 : (rc_preserves M (rc_publish (M_post) (t1)) )) (PreH9 : (rc_reservations_same M (rc_publish (M_post) (t1)) )) (PreH10 : (node_at M_post t1 n )) (PreH11 : (node_at M_post t2 n_2 )) (PreH12 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH13 : (store_type M_post t2 tr2 )) (PreH14 : (store_type M_post t1 tr1 )) (PreH15 : (retain_rel M t1 M_post )) (PreH16 : (rc_valid M_post )) (PreH17 : (rc_preserves M M_post )) (PreH18 : (retval = 0)) (PreH19 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH20 : ((node_a (n_2)) < 100)) (PreH21 : (0 <= (node_a (n_2)))) (PreH22 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH23 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH24 : (tr2 = (TVar ((node_a (n_2)))))) (PreH25 : ((node_tag (n_2)) = 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)) (PreH40 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (unify_rel tr1 (TVar ((node_a (n_2)))) s (sol_update (s) ((node_a ((Node (3) ((node_a (n_2))) (0))))) (tr1)) ) ”
  &&  “ (infer_result 2 M s t1 t2 0 (rc_publish (M_post) (t1)) (sol_update (s) ((node_a ((Node (3) ((node_a (n_2))) (0))))) (tr1)) ) ”
  &&  emp
).

Definition atype_unify2_return_wit_18_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 1 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 1 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_19_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 = t2)) (PreH34 : (retval = 0)),
  (store_world (rc_publish (M_post) (t2)) )
  **  (store_solution (rc_publish (M_post) (t2)) ( &( "res" ) ) (sol_update (s) ((node_a (n))) (tr2)) )
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (0 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 = t2)) (PreH34 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (unify_rel (TVar ((node_a (n)))) tr2 s (sol_update (s) ((node_a ((Node (3) ((node_a (n))) (0))))) (tr2)) ) ”
  &&  “ (infer_result 2 M s t2 t2 0 (rc_publish (M_post) (t2)) (sol_update (s) ((node_a ((Node (3) ((node_a (n))) (0))))) (tr2)) ) ”
  &&  emp
).

Definition atype_unify2_return_wit_20_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 <> t2)) (PreH34 : (retval = 0)),
  (store_world (rc_publish (M_post) (t2)) )
  **  (store_solution (rc_publish (M_post) (t2)) ( &( "res" ) ) (sol_update (s) ((node_a (n))) (tr2)) )
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (0 = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 2 M s t1 t2 0 M_post_2 s_post ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at (rc_publish (M_post) (t2)) t1 n )) (PreH2 : (node_at (rc_publish (M_post) (t2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_post) (t2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_post) (t2)) t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_post) (t2)) )) (PreH7 : (rc_preserves M (rc_publish (M_post) (t2)) )) (PreH8 : (rc_reservations_same M (rc_publish (M_post) (t2)) )) (PreH9 : (node_at M_post t1 n )) (PreH10 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_post t2 tr2 )) (PreH12 : (store_type M_post t1 tr1 )) (PreH13 : (retain_rel M t2 M_post )) (PreH14 : (rc_valid M_post )) (PreH15 : (rc_preserves M M_post )) (PreH16 : (retval = 0)) (PreH17 : (not_occur_final s (node_a (n)) tr2 )) (PreH18 : ((node_a (n)) < 100)) (PreH19 : (0 <= (node_a (n)))) (PreH20 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH21 : (n = (Node (3) ((node_a (n))) (0)))) (PreH22 : (tr1 = (TVar ((node_a (n)))))) (PreH23 : ((node_tag (n)) = 3)) (PreH24 : ((node_tag (n)) <= 3)) (PreH25 : (0 <= (node_tag (n)))) (PreH26 : (node_at M t1 n )) (PreH27 : (rc_valid M )) (PreH28 : (store_type M t1 tr1 )) (PreH29 : (store_type M t2 tr2 )) (PreH30 : (repr_rel_node s tr1 tr1 )) (PreH31 : (repr_rel_node s tr2 tr2 )) (PreH32 : (rc_capacity 2 M s t1 t2 )) (PreH33 : (t1 <> t2)) (PreH34 : (retval = 0)),
  TT && emp 
|--
  EX (M_post_2: RcState)  (s_post: sol) ,
  “ (unify_rel (TVar ((node_a (n)))) tr2 s (sol_update (s) ((node_a ((Node (3) ((node_a (n))) (0))))) (tr2)) ) ”
  &&  “ (infer_result 2 M s t1 t2 0 (rc_publish (M_post) (t2)) (sol_update (s) ((node_a ((Node (3) ((node_a (n))) (0))))) (tr2)) ) ”
  &&  emp
).

Definition atype_unify2_return_wit_21_same_node :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 1 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t2 t2 1 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_return_wit_22_distinct_nodes :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (M_post: RcState)  (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 1 M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  TT && emp 
|--
  EX (s_post: sol) ,
  “ (1 <> 0) ”
  &&  “ (infer_result 2 M s t1 t2 1 M s ) ”
  &&  “ (rc_preserves M M ) ”
  &&  “ (rc_reservations_same M M ) ”
  &&  emp
).

Definition atype_unify2_partial_solve_wit_1_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z)  (PreH1 : (rc_valid M )) (PreH2 : (store_type M t1 tr1 )) (PreH3 : (store_type M t2 tr2 )) (PreH4 : (repr_rel_node s tr1 tr1 )) (PreH5 : (repr_rel_node s tr2 tr2 )) (PreH6 : (rc_capacity 2 M s t1 t2 )) (PreH7 : (t1 = t2)),
  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (n: TypeNode) ,
  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_2_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z)  (PreH1 : (rc_valid M )) (PreH2 : (store_type M t1 tr1 )) (PreH3 : (store_type M t2 tr2 )) (PreH4 : (repr_rel_node s tr1 tr1 )) (PreH5 : (repr_rel_node s tr2 tr2 )) (PreH6 : (rc_capacity 2 M s t1 t2 )) (PreH7 : (t1 <> t2)),
  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (n: TypeNode) ,
  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_3_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (repr_rel_node s tr2 tr2 )) (PreH10 : (rc_capacity 2 M s t1 t2 )) (PreH11 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_4_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_a (n)) < 100)) (PreH2 : (0 <= (node_a (n)))) (PreH3 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (n = (Node (3) ((node_a (n))) (0)))) (PreH5 : (tr1 = (TVar ((node_a (n)))))) (PreH6 : ((node_tag (n)) = 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_5_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (repr_rel_node s tr2 tr2 )) (PreH10 : (rc_capacity 2 M s t1 t2 )) (PreH11 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_6_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_a (n)) < 100)) (PreH2 : (0 <= (node_a (n)))) (PreH3 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH4 : (n = (Node (3) ((node_a (n))) (0)))) (PreH5 : (tr1 = (TVar ((node_a (n)))))) (PreH6 : ((node_tag (n)) = 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_7_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t1)) < INT_MAX) ”
  &&  “ (0 < (rc_count (M) (t1))) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 = t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t1))) ”
  &&  “ ((rc_count (M) (t1)) < INT_MAX) ”
).

Definition atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 = t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t1))) ”
.

Definition atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 = t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t1)) < INT_MAX) ”
.

Definition atype_unify2_partial_solve_wit_7_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t2))) ”
  &&  “ ((rc_count (M) (t2)) < INT_MAX) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_7_same_node := atype_unify2_partial_solve_wit_7_same_node_pure -> atype_unify2_partial_solve_wit_7_same_node_aux.

Definition atype_unify2_partial_solve_wit_8_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t2)) < INT_MAX) ”
  &&  “ (0 < (rc_count (M) (t2))) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t2))) ”
  &&  “ ((rc_count (M) (t2)) < INT_MAX) ”
).

Definition atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t2))) ”
.

Definition atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n)) tr2 )) (PreH7 : ((node_a (n)) < 100)) (PreH8 : (0 <= (node_a (n)))) (PreH9 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH10 : (n = (Node (3) ((node_a (n))) (0)))) (PreH11 : (tr1 = (TVar ((node_a (n)))))) (PreH12 : ((node_tag (n)) = 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t2)) < INT_MAX) ”
.

Definition atype_unify2_partial_solve_wit_8_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n)) tr2 )) (PreH3 : ((node_a (n)) < 100)) (PreH4 : (0 <= (node_a (n)))) (PreH5 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH6 : (n = (Node (3) ((node_a (n))) (0)))) (PreH7 : (tr1 = (TVar ((node_a (n)))))) (PreH8 : ((node_tag (n)) = 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)) (PreH19 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t2))) ”
  &&  “ ((rc_count (M) (t2)) < INT_MAX) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_8_distinct_nodes := atype_unify2_partial_solve_wit_8_distinct_nodes_pure -> atype_unify2_partial_solve_wit_8_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_9_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retain_rel M t2 M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (retval = 0)) (PreH9 : (not_occur_final s (node_a (n)) tr2 )) (PreH10 : ((node_a (n)) < 100)) (PreH11 : (0 <= (node_a (n)))) (PreH12 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH13 : (n = (Node (3) ((node_a (n))) (0)))) (PreH14 : (tr1 = (TVar ((node_a (n)))))) (PreH15 : ((node_tag (n)) = 3)) (PreH16 : ((node_tag (n)) <= 3)) (PreH17 : (0 <= (node_tag (n)))) (PreH18 : (node_at M t1 n )) (PreH19 : (rc_valid M )) (PreH20 : (store_type M t1 tr1 )) (PreH21 : (store_type M t2 tr2 )) (PreH22 : (repr_rel_node s tr1 tr1 )) (PreH23 : (repr_rel_node s tr2 tr2 )) (PreH24 : (rc_capacity 2 M s t1 t2 )) (PreH25 : (t1 = t2)) (PreH26 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t1)) > 0) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
  &&  “ ((rc_reserved (M_post) (t1)) > 0) ”
).

Definition atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
.

Definition atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t1)) > 0) ”
.

Definition atype_unify2_partial_solve_wit_9_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retain_rel M t2 M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (retval = 0)) (PreH9 : (not_occur_final s (node_a (n)) tr2 )) (PreH10 : ((node_a (n)) < 100)) (PreH11 : (0 <= (node_a (n)))) (PreH12 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH13 : (n = (Node (3) ((node_a (n))) (0)))) (PreH14 : (tr1 = (TVar ((node_a (n)))))) (PreH15 : ((node_tag (n)) = 3)) (PreH16 : ((node_tag (n)) <= 3)) (PreH17 : (0 <= (node_tag (n)))) (PreH18 : (node_at M t1 n )) (PreH19 : (rc_valid M )) (PreH20 : (store_type M t1 tr1 )) (PreH21 : (store_type M t2 tr2 )) (PreH22 : (repr_rel_node s tr1 tr1 )) (PreH23 : (repr_rel_node s tr2 tr2 )) (PreH24 : (rc_capacity 2 M s t1 t2 )) (PreH25 : (t1 = t2)) (PreH26 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a (n)) old )) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (retain_rel M t2 M_post ) ”
  &&  “ ((rc_reserved (M_post) (t2)) > 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (retain_rel M t2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify2_partial_solve_wit_9_same_node := atype_unify2_partial_solve_wit_9_same_node_pure -> atype_unify2_partial_solve_wit_9_same_node_aux.

Definition atype_unify2_partial_solve_wit_10_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retain_rel M t2 M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (retval = 0)) (PreH9 : (not_occur_final s (node_a (n)) tr2 )) (PreH10 : ((node_a (n)) < 100)) (PreH11 : (0 <= (node_a (n)))) (PreH12 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH13 : (n = (Node (3) ((node_a (n))) (0)))) (PreH14 : (tr1 = (TVar ((node_a (n)))))) (PreH15 : ((node_tag (n)) = 3)) (PreH16 : ((node_tag (n)) <= 3)) (PreH17 : (0 <= (node_tag (n)))) (PreH18 : (node_at M t1 n )) (PreH19 : (rc_valid M )) (PreH20 : (store_type M t1 tr1 )) (PreH21 : (store_type M t2 tr2 )) (PreH22 : (repr_rel_node s tr1 tr1 )) (PreH23 : (repr_rel_node s tr2 tr2 )) (PreH24 : (rc_capacity 2 M s t1 t2 )) (PreH25 : (t1 <> t2)) (PreH26 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t2)) > 0) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 <> t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
  &&  “ ((rc_reserved (M_post) (t2)) > 0) ”
).

Definition atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 <> t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n))) (0)))) old )) ”
.

Definition atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH7 : (store_type M_post t2 tr2 )) (PreH8 : (store_type M_post t1 tr1 )) (PreH9 : (retain_rel M t2 M_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (retval = 0)) (PreH13 : (not_occur_final s (node_a (n)) tr2 )) (PreH14 : ((node_a (n)) < 100)) (PreH15 : (0 <= (node_a (n)))) (PreH16 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH17 : (n = (Node (3) ((node_a (n))) (0)))) (PreH18 : (tr1 = (TVar ((node_a (n)))))) (PreH19 : ((node_tag (n)) = 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 <> t2)) (PreH30 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t2)) > 0) ”
.

Definition atype_unify2_partial_solve_wit_10_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retain_rel M t2 M_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M M_post )) (PreH8 : (retval = 0)) (PreH9 : (not_occur_final s (node_a (n)) tr2 )) (PreH10 : ((node_a (n)) < 100)) (PreH11 : (0 <= (node_a (n)))) (PreH12 : (node_at M t1 (Node (3) ((node_a (n))) (0)) )) (PreH13 : (n = (Node (3) ((node_a (n))) (0)))) (PreH14 : (tr1 = (TVar ((node_a (n)))))) (PreH15 : ((node_tag (n)) = 3)) (PreH16 : ((node_tag (n)) <= 3)) (PreH17 : (0 <= (node_tag (n)))) (PreH18 : (node_at M t1 n )) (PreH19 : (rc_valid M )) (PreH20 : (store_type M t1 tr1 )) (PreH21 : (store_type M t2 tr2 )) (PreH22 : (repr_rel_node s tr1 tr1 )) (PreH23 : (repr_rel_node s tr2 tr2 )) (PreH24 : (rc_capacity 2 M s t1 t2 )) (PreH25 : (t1 <> t2)) (PreH26 : (retval = 0)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n))) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a (n)) old )) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (retain_rel M t2 M_post ) ”
  &&  “ ((rc_reserved (M_post) (t2)) > 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (retain_rel M t2 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n)) tr2 ) ”
  &&  “ ((node_a (n)) < 100) ”
  &&  “ (0 <= (node_a (n))) ”
  &&  “ (node_at M t1 (Node (3) ((node_a (n))) (0)) ) ”
  &&  “ (n = (Node (3) ((node_a (n))) (0))) ”
  &&  “ (tr1 = (TVar ((node_a (n))))) ”
  &&  “ ((node_tag (n)) = 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M_post (payload_keys (t1) ((Node (3) ((node_a (n))) (0)))) )
.

Definition atype_unify2_partial_solve_wit_10_distinct_nodes := atype_unify2_partial_solve_wit_10_distinct_nodes_pure -> atype_unify2_partial_solve_wit_10_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_11_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (repr_rel_node s tr2 tr2 )) (PreH10 : (rc_capacity 2 M s t1 t2 )) (PreH11 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_12_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <= 3)) (PreH3 : (0 <= (node_tag (n)))) (PreH4 : (node_at M t1 n )) (PreH5 : (rc_valid M )) (PreH6 : (store_type M t1 tr1 )) (PreH7 : (store_type M t2 tr2 )) (PreH8 : (repr_rel_node s tr1 tr1 )) (PreH9 : (repr_rel_node s tr2 tr2 )) (PreH10 : (rc_capacity 2 M s t1 t2 )) (PreH11 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (n_2: TypeNode) ,
  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_13_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n_2)) = 3)) (PreH2 : ((node_tag (n_2)) <= 3)) (PreH3 : (0 <= (node_tag (n_2)))) (PreH4 : (node_at M t2 n_2 )) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M t1 n )) (PreH9 : (rc_valid M )) (PreH10 : (store_type M t1 tr1 )) (PreH11 : (store_type M t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M s t1 t2 )) (PreH15 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_14_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_a (n_2)) < 100)) (PreH2 : (0 <= (node_a (n_2)))) (PreH3 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH5 : (tr2 = (TVar ((node_a (n_2)))))) (PreH6 : ((node_tag (n_2)) = 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n_2))) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_15_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t1)) < INT_MAX) ”
  &&  “ (0 < (rc_count (M) (t1))) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH7 : ((node_a (n_2)) < 100)) (PreH8 : (0 <= (node_a (n_2)))) (PreH9 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH10 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH11 : (tr2 = (TVar ((node_a (n_2)))))) (PreH12 : ((node_tag (n_2)) = 3)) (PreH13 : ((node_tag (n_2)) <= 3)) (PreH14 : (0 <= (node_tag (n_2)))) (PreH15 : (node_at M t2 n_2 )) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <= 3)) (PreH18 : (0 <= (node_tag (n)))) (PreH19 : (node_at M t1 n )) (PreH20 : (rc_valid M )) (PreH21 : (store_type M t1 tr1 )) (PreH22 : (store_type M t2 tr2 )) (PreH23 : (repr_rel_node s tr1 tr1 )) (PreH24 : (repr_rel_node s tr2 tr2 )) (PreH25 : (rc_capacity 2 M s t1 t2 )) (PreH26 : (t1 <> t2)) (PreH27 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t1))) ”
  &&  “ ((rc_count (M) (t1)) < INT_MAX) ”
).

Definition atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH7 : ((node_a (n_2)) < 100)) (PreH8 : (0 <= (node_a (n_2)))) (PreH9 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH10 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH11 : (tr2 = (TVar ((node_a (n_2)))))) (PreH12 : ((node_tag (n_2)) = 3)) (PreH13 : ((node_tag (n_2)) <= 3)) (PreH14 : (0 <= (node_tag (n_2)))) (PreH15 : (node_at M t2 n_2 )) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <= 3)) (PreH18 : (0 <= (node_tag (n)))) (PreH19 : (node_at M t1 n )) (PreH20 : (rc_valid M )) (PreH21 : (store_type M t1 tr1 )) (PreH22 : (store_type M t2 tr2 )) (PreH23 : (repr_rel_node s tr1 tr1 )) (PreH24 : (repr_rel_node s tr2 tr2 )) (PreH25 : (rc_capacity 2 M s t1 t2 )) (PreH26 : (t1 <> t2)) (PreH27 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (0 < (rc_count (M) (t1))) ”
.

Definition atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH7 : ((node_a (n_2)) < 100)) (PreH8 : (0 <= (node_a (n_2)))) (PreH9 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH10 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH11 : (tr2 = (TVar ((node_a (n_2)))))) (PreH12 : ((node_tag (n_2)) = 3)) (PreH13 : ((node_tag (n_2)) <= 3)) (PreH14 : (0 <= (node_tag (n_2)))) (PreH15 : (node_at M t2 n_2 )) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <= 3)) (PreH18 : (0 <= (node_tag (n)))) (PreH19 : (node_at M t1 n )) (PreH20 : (rc_valid M )) (PreH21 : (store_type M t1 tr1 )) (PreH22 : (store_type M t2 tr2 )) (PreH23 : (repr_rel_node s tr1 tr1 )) (PreH24 : (repr_rel_node s tr2 tr2 )) (PreH25 : (rc_capacity 2 M s t1 t2 )) (PreH26 : (t1 <> t2)) (PreH27 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_count (M) (t1)) < INT_MAX) ”
.

Definition atype_unify2_partial_solve_wit_15_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH3 : ((node_a (n_2)) < 100)) (PreH4 : (0 <= (node_a (n_2)))) (PreH5 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH6 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH7 : (tr2 = (TVar ((node_a (n_2)))))) (PreH8 : ((node_tag (n_2)) = 3)) (PreH9 : ((node_tag (n_2)) <= 3)) (PreH10 : (0 <= (node_tag (n_2)))) (PreH11 : (node_at M t2 n_2 )) (PreH12 : ((node_tag (n)) <> 3)) (PreH13 : ((node_tag (n)) <= 3)) (PreH14 : (0 <= (node_tag (n)))) (PreH15 : (node_at M t1 n )) (PreH16 : (rc_valid M )) (PreH17 : (store_type M t1 tr1 )) (PreH18 : (store_type M t2 tr2 )) (PreH19 : (repr_rel_node s tr1 tr1 )) (PreH20 : (repr_rel_node s tr2 tr2 )) (PreH21 : (rc_capacity 2 M s t1 t2 )) (PreH22 : (t1 <> t2)) (PreH23 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t1))) ”
  &&  “ ((rc_count (M) (t1)) < INT_MAX) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr1 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_15_distinct_nodes := atype_unify2_partial_solve_wit_15_distinct_nodes_pure -> atype_unify2_partial_solve_wit_15_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_16_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (retain_rel M t1 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (retval = 0)) (PreH10 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH11 : ((node_a (n_2)) < 100)) (PreH12 : (0 <= (node_a (n_2)))) (PreH13 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH14 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH15 : (tr2 = (TVar ((node_a (n_2)))))) (PreH16 : ((node_tag (n_2)) = 3)) (PreH17 : ((node_tag (n_2)) <= 3)) (PreH18 : (0 <= (node_tag (n_2)))) (PreH19 : (node_at M t2 n_2 )) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (repr_rel_node s tr2 tr2 )) (PreH29 : (rc_capacity 2 M s t1 t2 )) (PreH30 : (t1 <> t2)) (PreH31 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t1)) > 0) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n_2))) (0)))) old )) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t2 n_2 )) (PreH7 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (store_type M_post t1 tr1 )) (PreH10 : (retain_rel M t1 M_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M M_post )) (PreH13 : (retval = 0)) (PreH14 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH15 : ((node_a (n_2)) < 100)) (PreH16 : (0 <= (node_a (n_2)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH18 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n_2)))))) (PreH20 : ((node_tag (n_2)) = 3)) (PreH21 : ((node_tag (n_2)) <= 3)) (PreH22 : (0 <= (node_tag (n_2)))) (PreH23 : (node_at M t2 n_2 )) (PreH24 : ((node_tag (n)) <> 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M t1 n )) (PreH28 : (rc_valid M )) (PreH29 : (store_type M t1 tr1 )) (PreH30 : (store_type M t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M s t1 t2 )) (PreH34 : (t1 <> t2)) (PreH35 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n_2))) (0)))) old )) ”
  &&  “ ((rc_reserved (M_post) (t1)) > 0) ”
).

Definition atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t2 n_2 )) (PreH7 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (store_type M_post t1 tr1 )) (PreH10 : (retain_rel M t1 M_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M M_post )) (PreH13 : (retval = 0)) (PreH14 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH15 : ((node_a (n_2)) < 100)) (PreH16 : (0 <= (node_a (n_2)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH18 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n_2)))))) (PreH20 : ((node_tag (n_2)) = 3)) (PreH21 : ((node_tag (n_2)) <= 3)) (PreH22 : (0 <= (node_tag (n_2)))) (PreH23 : (node_at M t2 n_2 )) (PreH24 : ((node_tag (n)) <> 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M t1 n )) (PreH28 : (rc_valid M )) (PreH29 : (store_type M t1 tr1 )) (PreH30 : (store_type M t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M s t1 t2 )) (PreH34 : (t1 <> t2)) (PreH35 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ forall (old : TypeTree), ~((solution_at s (node_a ((Node (3) ((node_a (n_2))) (0)))) old )) ”
.

Definition atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_2 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (retval <= INT_MAX)) (PreH2 : ((node_a (n_2)) <= INT_MAX)) (PreH3 : (retval >= INT_MIN)) (PreH4 : ((node_a (n_2)) >= INT_MIN)) (PreH5 : (node_at M_post t1 n )) (PreH6 : (node_at M_post t2 n_2 )) (PreH7 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (store_type M_post t1 tr1 )) (PreH10 : (retain_rel M t1 M_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M M_post )) (PreH13 : (retval = 0)) (PreH14 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH15 : ((node_a (n_2)) < 100)) (PreH16 : (0 <= (node_a (n_2)))) (PreH17 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH18 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH19 : (tr2 = (TVar ((node_a (n_2)))))) (PreH20 : ((node_tag (n_2)) = 3)) (PreH21 : ((node_tag (n_2)) <= 3)) (PreH22 : (0 <= (node_tag (n_2)))) (PreH23 : (node_at M t2 n_2 )) (PreH24 : ((node_tag (n)) <> 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M t1 n )) (PreH28 : (rc_valid M )) (PreH29 : (store_type M t1 tr1 )) (PreH30 : (store_type M t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M s t1 t2 )) (PreH34 : (t1 <> t2)) (PreH35 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
  **  ((( &( "occur" ) )) # Int  |-> retval)
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ ((rc_reserved (M_post) (t1)) > 0) ”
.

Definition atype_unify2_partial_solve_wit_16_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_post: RcState)  (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t2 n_2 )) (PreH3 : (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (retain_rel M t1 M_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M M_post )) (PreH9 : (retval = 0)) (PreH10 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH11 : ((node_a (n_2)) < 100)) (PreH12 : (0 <= (node_a (n_2)))) (PreH13 : (node_at M t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH14 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH15 : (tr2 = (TVar ((node_a (n_2)))))) (PreH16 : ((node_tag (n_2)) = 3)) (PreH17 : ((node_tag (n_2)) <= 3)) (PreH18 : (0 <= (node_tag (n_2)))) (PreH19 : (node_at M t2 n_2 )) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (repr_rel_node s tr2 tr2 )) (PreH29 : (rc_capacity 2 M s t1 t2 )) (PreH30 : (t1 <> t2)) (PreH31 : (retval = 0)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (0 <= (node_a (n_2))) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ forall (old : TypeTree), ~((solution_at s (node_a (n_2)) old )) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr1 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (retain_rel M t1 M_post ) ”
  &&  “ ((rc_reserved (M_post) (t1)) > 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (node_at M_post t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (retain_rel M t1 M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (retval = 0) ”
  &&  “ (not_occur_final s (node_a (n_2)) tr1 ) ”
  &&  “ ((node_a (n_2)) < 100) ”
  &&  “ (0 <= (node_a (n_2))) ”
  &&  “ (node_at M t2 (Node (3) ((node_a (n_2))) (0)) ) ”
  &&  “ (n_2 = (Node (3) ((node_a (n_2))) (0))) ”
  &&  “ (tr2 = (TVar ((node_a (n_2))))) ”
  &&  “ ((node_tag (n_2)) = 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  “ (retval = 0) ”
  &&  (store_solution M ( &( "res" ) ) s )
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M_post (payload_keys (t2) ((Node (3) ((node_a (n_2))) (0)))) )
.

Definition atype_unify2_partial_solve_wit_16_distinct_nodes := atype_unify2_partial_solve_wit_16_distinct_nodes_pure -> atype_unify2_partial_solve_wit_16_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_17_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <= 3)) (PreH4 : (0 <= (node_tag (n)))) (PreH5 : (node_at M t1 n )) (PreH6 : (rc_valid M )) (PreH7 : (store_type M t1 tr1 )) (PreH8 : (store_type M t2 tr2 )) (PreH9 : (repr_rel_node s tr1 tr1 )) (PreH10 : (repr_rel_node s tr2 tr2 )) (PreH11 : (rc_capacity 2 M s t1 t2 )) (PreH12 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_18_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <= 3)) (PreH4 : (0 <= (node_tag (n)))) (PreH5 : (node_at M t1 n )) (PreH6 : (rc_valid M )) (PreH7 : (store_type M t1 tr1 )) (PreH8 : (store_type M t2 tr2 )) (PreH9 : (repr_rel_node s tr1 tr1 )) (PreH10 : (repr_rel_node s tr2 tr2 )) (PreH11 : (rc_capacity 2 M s t1 t2 )) (PreH12 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_19_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 3)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <= 3)) (PreH4 : (0 <= (node_tag (n)))) (PreH5 : (node_at M t1 n )) (PreH6 : (rc_valid M )) (PreH7 : (store_type M t1 tr1 )) (PreH8 : (store_type M t2 tr2 )) (PreH9 : (repr_rel_node s tr1 tr1 )) (PreH10 : (repr_rel_node s tr2 tr2 )) (PreH11 : (rc_capacity 2 M s t1 t2 )) (PreH12 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_20_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : ((node_tag (n)) = (node_tag (n_2)))) (PreH3 : ((node_tag (n_2)) <> 3)) (PreH4 : ((node_tag (n_2)) <= 3)) (PreH5 : (0 <= (node_tag (n_2)))) (PreH6 : (node_at M t2 n_2 )) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a: TypeTree)  (b: TypeTree) ,
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_21_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 1)) (PreH2 : ((node_tag (n)) <> 3)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <= 3)) (PreH5 : (0 <= (node_tag (n)))) (PreH6 : (node_at M t1 n )) (PreH7 : (rc_valid M )) (PreH8 : (store_type M t1 tr1 )) (PreH9 : (store_type M t2 tr2 )) (PreH10 : (repr_rel_node s tr1 tr1 )) (PreH11 : (repr_rel_node s tr2 tr2 )) (PreH12 : (rc_capacity 2 M s t1 t2 )) (PreH13 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a: TypeTree)  (b: TypeTree) ,
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_22_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TArrow (a) (b)))) (PreH4 : ((node_tag (n)) = 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M t1 n )) (PreH14 : (rc_valid M )) (PreH15 : (store_type M t1 tr1 )) (PreH16 : (store_type M t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M s t1 t2 )) (PreH20 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a_2: TypeTree)  (b_2: TypeTree) ,
  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TArrow (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_23_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TArrow (a) (b)))) (PreH4 : ((node_tag (n)) = 1)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_24_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : (store_type M (node_b (n_2)) b_2 )) (PreH2 : (store_type M (node_a (n_2)) a_2 )) (PreH3 : (tr2 = (TArrow (a_2) (b_2)))) (PreH4 : (store_type M (node_b (n)) b )) (PreH5 : (store_type M (node_a (n)) a )) (PreH6 : (tr1 = (TArrow (a) (b)))) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : ((node_tag (n)) = (node_tag (n_2)))) (PreH9 : ((node_tag (n_2)) <> 3)) (PreH10 : ((node_tag (n_2)) <= 3)) (PreH11 : (0 <= (node_tag (n_2)))) (PreH12 : (node_at M t2 n_2 )) (PreH13 : ((node_tag (n)) <> 3)) (PreH14 : ((node_tag (n)) <= 3)) (PreH15 : (0 <= (node_tag (n)))) (PreH16 : (node_at M t1 n )) (PreH17 : (rc_valid M )) (PreH18 : (store_type M t1 tr1 )) (PreH19 : (store_type M t2 tr2 )) (PreH20 : (repr_rel_node s tr1 tr1 )) (PreH21 : (repr_rel_node s tr2 tr2 )) (PreH22 : (rc_capacity 2 M s t1 t2 )) (PreH23 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n_2)) <= INT_MAX)) (PreH3 : ((node_tag (n)) >= INT_MIN)) (PreH4 : ((node_tag (n_2)) >= INT_MIN)) (PreH5 : (store_type M (node_b (n_2)) b_2 )) (PreH6 : (store_type M (node_a (n_2)) a_2 )) (PreH7 : (tr2 = (TArrow (a_2) (b_2)))) (PreH8 : (store_type M (node_b (n)) b )) (PreH9 : (store_type M (node_a (n)) a )) (PreH10 : (tr1 = (TArrow (a) (b)))) (PreH11 : ((node_tag (n)) = 1)) (PreH12 : ((node_tag (n)) = (node_tag (n_2)))) (PreH13 : ((node_tag (n_2)) <> 3)) (PreH14 : ((node_tag (n_2)) <= 3)) (PreH15 : (0 <= (node_tag (n_2)))) (PreH16 : (node_at M t2 n_2 )) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
).

Definition atype_unify2_partial_solve_wit_24_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n_2)) <= INT_MAX)) (PreH3 : ((node_tag (n)) >= INT_MIN)) (PreH4 : ((node_tag (n_2)) >= INT_MIN)) (PreH5 : (store_type M (node_b (n_2)) b_2 )) (PreH6 : (store_type M (node_a (n_2)) a_2 )) (PreH7 : (tr2 = (TArrow (a_2) (b_2)))) (PreH8 : (store_type M (node_b (n)) b )) (PreH9 : (store_type M (node_a (n)) a )) (PreH10 : (tr1 = (TArrow (a) (b)))) (PreH11 : ((node_tag (n)) = 1)) (PreH12 : ((node_tag (n)) = (node_tag (n_2)))) (PreH13 : ((node_tag (n_2)) <> 3)) (PreH14 : ((node_tag (n_2)) <= 3)) (PreH15 : (0 <= (node_tag (n_2)))) (PreH16 : (node_at M t2 n_2 )) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M t1 n )) (PreH21 : (rc_valid M )) (PreH22 : (store_type M t1 tr1 )) (PreH23 : (store_type M t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M s t1 t2 )) (PreH27 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
.

Definition atype_unify2_partial_solve_wit_24_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : (store_type M (node_b (n_2)) b_2 )) (PreH2 : (store_type M (node_a (n_2)) a_2 )) (PreH3 : (tr2 = (TArrow (a_2) (b_2)))) (PreH4 : (store_type M (node_b (n)) b )) (PreH5 : (store_type M (node_a (n)) a )) (PreH6 : (tr1 = (TArrow (a) (b)))) (PreH7 : ((node_tag (n)) = 1)) (PreH8 : ((node_tag (n)) = (node_tag (n_2)))) (PreH9 : ((node_tag (n_2)) <> 3)) (PreH10 : ((node_tag (n_2)) <= 3)) (PreH11 : (0 <= (node_tag (n_2)))) (PreH12 : (node_at M t2 n_2 )) (PreH13 : ((node_tag (n)) <> 3)) (PreH14 : ((node_tag (n)) <= 3)) (PreH15 : (0 <= (node_tag (n)))) (PreH16 : (node_at M t1 n )) (PreH17 : (rc_valid M )) (PreH18 : (store_type M t1 tr1 )) (PreH19 : (store_type M t2 tr2 )) (PreH20 : (repr_rel_node s tr1 tr1 )) (PreH21 : (repr_rel_node s tr2 tr2 )) (PreH22 : (rc_capacity 2 M s t1 t2 )) (PreH23 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TArrow (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_24_distinct_nodes := atype_unify2_partial_solve_wit_24_distinct_nodes_pure -> atype_unify2_partial_solve_wit_24_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_25_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TArrow (a) (b)))) (PreH4 : ((node_tag (n)) = 1)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (store_type M (node_b (n)) b )) (PreH4 : (store_type M (node_a (n)) a )) (PreH5 : (tr1 = (TArrow (a) (b)))) (PreH6 : ((node_tag (n)) = 1)) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
).

Definition atype_unify2_partial_solve_wit_25_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (store_type M (node_b (n)) b )) (PreH4 : (store_type M (node_a (n)) a )) (PreH5 : (tr1 = (TArrow (a) (b)))) (PreH6 : ((node_tag (n)) = 1)) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
.

Definition atype_unify2_partial_solve_wit_25_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TArrow (a) (b)))) (PreH4 : ((node_tag (n)) = 1)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M t1 n )) (PreH10 : (rc_valid M )) (PreH11 : (store_type M t1 tr1 )) (PreH12 : (store_type M t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M s t1 t2 )) (PreH16 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_25_same_node := atype_unify2_partial_solve_wit_25_same_node_pure -> atype_unify2_partial_solve_wit_25_same_node_aux.

Definition atype_unify2_partial_solve_wit_26_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TArrow (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TArrow (a) (b)))) (PreH22 : ((node_tag (n)) = 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TArrow (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_27_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TArrow (a) (b)))) (PreH16 : ((node_tag (n)) = 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_28_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TArrow (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TArrow (a) (b)))) (PreH22 : ((node_tag (n)) = 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TArrow (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_29_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TArrow (a) (b)))) (PreH16 : ((node_tag (n)) = 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_30_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TArrow (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TArrow (a) (b)))) (PreH22 : ((node_tag (n)) = 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (node_at M_post t2 n_2 )) (PreH6 : (store_type M_post t2 tr2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post (node_a (n)) a )) (PreH9 : (store_type M_post (node_b (n)) b )) (PreH10 : (store_type M_post (node_a (n_2)) a_2 )) (PreH11 : (store_type M_post (node_b (n_2)) b_2 )) (PreH12 : (retval = 0)) (PreH13 : (unify_rel a a_2 s s_post )) (PreH14 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH15 : (rc_valid M_post )) (PreH16 : (rc_preserves M M_post )) (PreH17 : (rc_reservations_same M M_post )) (PreH18 : (store_type M (node_b (n_2)) b_2 )) (PreH19 : (store_type M (node_a (n_2)) a_2 )) (PreH20 : (tr2 = (TArrow (a_2) (b_2)))) (PreH21 : (store_type M (node_b (n)) b )) (PreH22 : (store_type M (node_a (n)) a )) (PreH23 : (tr1 = (TArrow (a) (b)))) (PreH24 : ((node_tag (n)) = 1)) (PreH25 : ((node_tag (n)) = (node_tag (n_2)))) (PreH26 : ((node_tag (n_2)) <> 3)) (PreH27 : ((node_tag (n_2)) <= 3)) (PreH28 : (0 <= (node_tag (n_2)))) (PreH29 : (node_at M t2 n_2 )) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M t1 n )) (PreH34 : (rc_valid M )) (PreH35 : (store_type M t1 tr1 )) (PreH36 : (store_type M t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M s t1 t2 )) (PreH40 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
).

Definition atype_unify2_partial_solve_wit_30_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (node_at M_post t2 n_2 )) (PreH6 : (store_type M_post t2 tr2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post (node_a (n)) a )) (PreH9 : (store_type M_post (node_b (n)) b )) (PreH10 : (store_type M_post (node_a (n_2)) a_2 )) (PreH11 : (store_type M_post (node_b (n_2)) b_2 )) (PreH12 : (retval = 0)) (PreH13 : (unify_rel a a_2 s s_post )) (PreH14 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH15 : (rc_valid M_post )) (PreH16 : (rc_preserves M M_post )) (PreH17 : (rc_reservations_same M M_post )) (PreH18 : (store_type M (node_b (n_2)) b_2 )) (PreH19 : (store_type M (node_a (n_2)) a_2 )) (PreH20 : (tr2 = (TArrow (a_2) (b_2)))) (PreH21 : (store_type M (node_b (n)) b )) (PreH22 : (store_type M (node_a (n)) a )) (PreH23 : (tr1 = (TArrow (a) (b)))) (PreH24 : ((node_tag (n)) = 1)) (PreH25 : ((node_tag (n)) = (node_tag (n_2)))) (PreH26 : ((node_tag (n_2)) <> 3)) (PreH27 : ((node_tag (n_2)) <= 3)) (PreH28 : (0 <= (node_tag (n_2)))) (PreH29 : (node_at M t2 n_2 )) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M t1 n )) (PreH34 : (rc_valid M )) (PreH35 : (store_type M t1 tr1 )) (PreH36 : (store_type M t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M s t1 t2 )) (PreH40 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
.

Definition atype_unify2_partial_solve_wit_30_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TArrow (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TArrow (a) (b)))) (PreH22 : ((node_tag (n)) = 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M t1 n )) (PreH32 : (rc_valid M )) (PreH33 : (store_type M t1 tr1 )) (PreH34 : (store_type M t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M s t1 t2 )) (PreH38 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TArrow (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_30_distinct_nodes := atype_unify2_partial_solve_wit_30_distinct_nodes_pure -> atype_unify2_partial_solve_wit_30_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_31_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TArrow (a) (b)))) (PreH16 : ((node_tag (n)) = 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (store_type M_post (node_a (n)) a )) (PreH8 : (store_type M_post (node_b (n)) b )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n)) b )) (PreH16 : (store_type M (node_a (n)) a )) (PreH17 : (tr1 = (TArrow (a) (b)))) (PreH18 : ((node_tag (n)) = 1)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (repr_rel_node s tr2 tr2 )) (PreH29 : (rc_capacity 2 M s t1 t2 )) (PreH30 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
).

Definition atype_unify2_partial_solve_wit_31_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (store_type M_post (node_a (n)) a )) (PreH8 : (store_type M_post (node_b (n)) b )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n)) b )) (PreH16 : (store_type M (node_a (n)) a )) (PreH17 : (tr1 = (TArrow (a) (b)))) (PreH18 : ((node_tag (n)) = 1)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <= 3)) (PreH22 : (0 <= (node_tag (n)))) (PreH23 : (node_at M t1 n )) (PreH24 : (rc_valid M )) (PreH25 : (store_type M t1 tr1 )) (PreH26 : (store_type M t2 tr2 )) (PreH27 : (repr_rel_node s tr1 tr1 )) (PreH28 : (repr_rel_node s tr2 tr2 )) (PreH29 : (rc_capacity 2 M s t1 t2 )) (PreH30 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  ((( &( "arrow_to2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "arrow_to1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "arrow_from2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "arrow_from1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
.

Definition atype_unify2_partial_solve_wit_31_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TArrow (a) (b)))) (PreH16 : ((node_tag (n)) = 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TArrow (a) (b))) ”
  &&  “ ((node_tag (n)) = 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_31_same_node := atype_unify2_partial_solve_wit_31_same_node_pure -> atype_unify2_partial_solve_wit_31_same_node_aux.

Definition atype_unify2_partial_solve_wit_32_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <= 3)) (PreH6 : (0 <= (node_tag (n)))) (PreH7 : (node_at M t1 n )) (PreH8 : (rc_valid M )) (PreH9 : (store_type M t1 tr1 )) (PreH10 : (store_type M t2 tr2 )) (PreH11 : (repr_rel_node s tr1 tr1 )) (PreH12 : (repr_rel_node s tr2 tr2 )) (PreH13 : (rc_capacity 2 M s t1 t2 )) (PreH14 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a: TypeTree)  (b: TypeTree) ,
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_33_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) = 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : ((node_tag (n)) = (node_tag (n_2)))) (PreH4 : ((node_tag (n_2)) <> 3)) (PreH5 : ((node_tag (n_2)) <= 3)) (PreH6 : (0 <= (node_tag (n_2)))) (PreH7 : (node_at M t2 n_2 )) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a: TypeTree)  (b: TypeTree) ,
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_34_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TApply (a) (b)))) (PreH4 : ((node_tag (n)) = 2)) (PreH5 : ((node_tag (n)) <> 1)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_35_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TApply (a) (b)))) (PreH4 : ((node_tag (n)) = 2)) (PreH5 : ((node_tag (n)) <> 1)) (PreH6 : ((node_tag (n)) = (node_tag (n_2)))) (PreH7 : ((node_tag (n_2)) <> 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M t1 n )) (PreH15 : (rc_valid M )) (PreH16 : (store_type M t1 tr1 )) (PreH17 : (store_type M t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M s t1 t2 )) (PreH21 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  EX (a_2: TypeTree)  (b_2: TypeTree) ,
  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TApply (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_36_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TApply (a) (b)))) (PreH4 : ((node_tag (n)) = 2)) (PreH5 : ((node_tag (n)) <> 1)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (store_type M (node_b (n)) b )) (PreH4 : (store_type M (node_a (n)) a )) (PreH5 : (tr1 = (TApply (a) (b)))) (PreH6 : ((node_tag (n)) = 2)) (PreH7 : ((node_tag (n)) <> 1)) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (repr_rel_node s tr2 tr2 )) (PreH18 : (rc_capacity 2 M s t1 t2 )) (PreH19 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
).

Definition atype_unify2_partial_solve_wit_36_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n)) >= INT_MIN)) (PreH3 : (store_type M (node_b (n)) b )) (PreH4 : (store_type M (node_a (n)) a )) (PreH5 : (tr1 = (TApply (a) (b)))) (PreH6 : ((node_tag (n)) = 2)) (PreH7 : ((node_tag (n)) <> 1)) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (repr_rel_node s tr2 tr2 )) (PreH18 : (rc_capacity 2 M s t1 t2 )) (PreH19 : (t1 = t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
.

Definition atype_unify2_partial_solve_wit_36_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree)  (PreH1 : (store_type M (node_b (n)) b )) (PreH2 : (store_type M (node_a (n)) a )) (PreH3 : (tr1 = (TApply (a) (b)))) (PreH4 : ((node_tag (n)) = 2)) (PreH5 : ((node_tag (n)) <> 1)) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <> 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M t1 n )) (PreH11 : (rc_valid M )) (PreH12 : (store_type M t1 tr1 )) (PreH13 : (store_type M t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M s t1 t2 )) (PreH17 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (rc_capacity 0 M s (node_a (n)) (node_a (n)) ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_36_same_node := atype_unify2_partial_solve_wit_36_same_node_pure -> atype_unify2_partial_solve_wit_36_same_node_aux.

Definition atype_unify2_partial_solve_wit_37_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : (store_type M (node_b (n_2)) b_2 )) (PreH2 : (store_type M (node_a (n_2)) a_2 )) (PreH3 : (tr2 = (TApply (a_2) (b_2)))) (PreH4 : (store_type M (node_b (n)) b )) (PreH5 : (store_type M (node_a (n)) a )) (PreH6 : (tr1 = (TApply (a) (b)))) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : ((node_tag (n)) = (node_tag (n_2)))) (PreH10 : ((node_tag (n_2)) <> 3)) (PreH11 : ((node_tag (n_2)) <= 3)) (PreH12 : (0 <= (node_tag (n_2)))) (PreH13 : (node_at M t2 n_2 )) (PreH14 : ((node_tag (n)) <> 3)) (PreH15 : ((node_tag (n)) <= 3)) (PreH16 : (0 <= (node_tag (n)))) (PreH17 : (node_at M t1 n )) (PreH18 : (rc_valid M )) (PreH19 : (store_type M t1 tr1 )) (PreH20 : (store_type M t2 tr2 )) (PreH21 : (repr_rel_node s tr1 tr1 )) (PreH22 : (repr_rel_node s tr2 tr2 )) (PreH23 : (rc_capacity 2 M s t1 t2 )) (PreH24 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n_2)) <= INT_MAX)) (PreH3 : ((node_tag (n)) >= INT_MIN)) (PreH4 : ((node_tag (n_2)) >= INT_MIN)) (PreH5 : (store_type M (node_b (n_2)) b_2 )) (PreH6 : (store_type M (node_a (n_2)) a_2 )) (PreH7 : (tr2 = (TApply (a_2) (b_2)))) (PreH8 : (store_type M (node_b (n)) b )) (PreH9 : (store_type M (node_a (n)) a )) (PreH10 : (tr1 = (TApply (a) (b)))) (PreH11 : ((node_tag (n)) = 2)) (PreH12 : ((node_tag (n)) <> 1)) (PreH13 : ((node_tag (n)) = (node_tag (n_2)))) (PreH14 : ((node_tag (n_2)) <> 3)) (PreH15 : ((node_tag (n_2)) <= 3)) (PreH16 : (0 <= (node_tag (n_2)))) (PreH17 : (node_at M t2 n_2 )) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
).

Definition atype_unify2_partial_solve_wit_37_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : ((node_tag (n)) <= INT_MAX)) (PreH2 : ((node_tag (n_2)) <= INT_MAX)) (PreH3 : ((node_tag (n)) >= INT_MIN)) (PreH4 : ((node_tag (n_2)) >= INT_MIN)) (PreH5 : (store_type M (node_b (n_2)) b_2 )) (PreH6 : (store_type M (node_a (n_2)) a_2 )) (PreH7 : (tr2 = (TApply (a_2) (b_2)))) (PreH8 : (store_type M (node_b (n)) b )) (PreH9 : (store_type M (node_a (n)) a )) (PreH10 : (tr1 = (TApply (a) (b)))) (PreH11 : ((node_tag (n)) = 2)) (PreH12 : ((node_tag (n)) <> 1)) (PreH13 : ((node_tag (n)) = (node_tag (n_2)))) (PreH14 : ((node_tag (n_2)) <> 3)) (PreH15 : ((node_tag (n_2)) <= 3)) (PreH16 : (0 <= (node_tag (n_2)))) (PreH17 : (node_at M t2 n_2 )) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M t1 n )) (PreH22 : (rc_valid M )) (PreH23 : (store_type M t1 tr1 )) (PreH24 : (store_type M t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M s t1 t2 )) (PreH28 : (t1 <> t2)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
.

Definition atype_unify2_partial_solve_wit_37_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree)  (PreH1 : (store_type M (node_b (n_2)) b_2 )) (PreH2 : (store_type M (node_a (n_2)) a_2 )) (PreH3 : (tr2 = (TApply (a_2) (b_2)))) (PreH4 : (store_type M (node_b (n)) b )) (PreH5 : (store_type M (node_a (n)) a )) (PreH6 : (tr1 = (TApply (a) (b)))) (PreH7 : ((node_tag (n)) = 2)) (PreH8 : ((node_tag (n)) <> 1)) (PreH9 : ((node_tag (n)) = (node_tag (n_2)))) (PreH10 : ((node_tag (n_2)) <> 3)) (PreH11 : ((node_tag (n_2)) <= 3)) (PreH12 : (0 <= (node_tag (n_2)))) (PreH13 : (node_at M t2 n_2 )) (PreH14 : ((node_tag (n)) <> 3)) (PreH15 : ((node_tag (n)) <= 3)) (PreH16 : (0 <= (node_tag (n)))) (PreH17 : (node_at M t1 n )) (PreH18 : (rc_valid M )) (PreH19 : (store_type M t1 tr1 )) (PreH20 : (store_type M t2 tr2 )) (PreH21 : (repr_rel_node s tr1 tr1 )) (PreH22 : (repr_rel_node s tr2 tr2 )) (PreH23 : (rc_capacity 2 M s t1 t2 )) (PreH24 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn")) # Ptr  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ (rc_valid M ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (rc_capacity 0 M s (node_a (n)) (node_a (n_2)) ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TApply (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_37_distinct_nodes := atype_unify2_partial_solve_wit_37_distinct_nodes_pure -> atype_unify2_partial_solve_wit_37_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_38_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TApply (a) (b)))) (PreH16 : ((node_tag (n)) = 2)) (PreH17 : ((node_tag (n)) <> 1)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_39_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TApply (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TApply (a) (b)))) (PreH22 : ((node_tag (n)) = 2)) (PreH23 : ((node_tag (n)) <> 1)) (PreH24 : ((node_tag (n)) = (node_tag (n_2)))) (PreH25 : ((node_tag (n_2)) <> 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)),
  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TApply (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_40_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TApply (a) (b)))) (PreH16 : ((node_tag (n)) = 2)) (PreH17 : ((node_tag (n)) <> 1)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_41_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TApply (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TApply (a) (b)))) (PreH22 : ((node_tag (n)) = 2)) (PreH23 : ((node_tag (n)) <> 1)) (PreH24 : ((node_tag (n)) = (node_tag (n_2)))) (PreH25 : ((node_tag (n_2)) <> 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TApply (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_42_same_node_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TApply (a) (b)))) (PreH16 : ((node_tag (n)) = 2)) (PreH17 : ((node_tag (n)) <> 1)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (store_type M_post (node_a (n)) a )) (PreH8 : (store_type M_post (node_b (n)) b )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n)) b )) (PreH16 : (store_type M (node_a (n)) a )) (PreH17 : (tr1 = (TApply (a) (b)))) (PreH18 : ((node_tag (n)) = 2)) (PreH19 : ((node_tag (n)) <> 1)) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <> 3)) (PreH22 : ((node_tag (n)) <= 3)) (PreH23 : (0 <= (node_tag (n)))) (PreH24 : (node_at M t1 n )) (PreH25 : (rc_valid M )) (PreH26 : (store_type M t1 tr1 )) (PreH27 : (store_type M t2 tr2 )) (PreH28 : (repr_rel_node s tr1 tr1 )) (PreH29 : (repr_rel_node s tr2 tr2 )) (PreH30 : (rc_capacity 2 M s t1 t2 )) (PreH31 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
).

Definition atype_unify2_partial_solve_wit_42_same_node_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (store_type M_post t1 tr1 )) (PreH7 : (store_type M_post (node_a (n)) a )) (PreH8 : (store_type M_post (node_b (n)) b )) (PreH9 : (retval = 0)) (PreH10 : (unify_rel a a s s_post )) (PreH11 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M M_post )) (PreH14 : (rc_reservations_same M M_post )) (PreH15 : (store_type M (node_b (n)) b )) (PreH16 : (store_type M (node_a (n)) a )) (PreH17 : (tr1 = (TApply (a) (b)))) (PreH18 : ((node_tag (n)) = 2)) (PreH19 : ((node_tag (n)) <> 1)) (PreH20 : ((node_tag (n)) <> 3)) (PreH21 : ((node_tag (n)) <> 3)) (PreH22 : ((node_tag (n)) <= 3)) (PreH23 : (0 <= (node_tag (n)))) (PreH24 : (node_at M t1 n )) (PreH25 : (rc_valid M )) (PreH26 : (store_type M t1 tr1 )) (PreH27 : (store_type M t2 tr2 )) (PreH28 : (repr_rel_node s tr1 tr1 )) (PreH29 : (repr_rel_node s tr2 tr2 )) (PreH30 : (rc_capacity 2 M s t1 t2 )) (PreH31 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
.

Definition atype_unify2_partial_solve_wit_42_same_node_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (a: TypeTree) (b: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) a )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval = 0)) (PreH8 : (unify_rel a a s s_post )) (PreH9 : (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH10 : (rc_valid M_post )) (PreH11 : (rc_preserves M M_post )) (PreH12 : (rc_reservations_same M M_post )) (PreH13 : (store_type M (node_b (n)) b )) (PreH14 : (store_type M (node_a (n)) a )) (PreH15 : (tr1 = (TApply (a) (b)))) (PreH16 : ((node_tag (n)) = 2)) (PreH17 : ((node_tag (n)) <> 1)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <> 3)) (PreH20 : ((node_tag (n)) <= 3)) (PreH21 : (0 <= (node_tag (n)))) (PreH22 : (node_at M t1 n )) (PreH23 : (rc_valid M )) (PreH24 : (store_type M t1 tr1 )) (PreH25 : (store_type M t2 tr2 )) (PreH26 : (repr_rel_node s tr1 tr1 )) (PreH27 : (repr_rel_node s tr2 tr2 )) (PreH28 : (rc_capacity 2 M s t1 t2 )) (PreH29 : (t1 = t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))) )
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_42_same_node := atype_unify2_partial_solve_wit_42_same_node_pure -> atype_unify2_partial_solve_wit_42_same_node_aux.

Definition atype_unify2_partial_solve_wit_43_distinct_nodes_pure :=
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TApply (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TApply (a) (b)))) (PreH22 : ((node_tag (n)) = 2)) (PreH23 : ((node_tag (n)) <> 1)) (PreH24 : ((node_tag (n)) = (node_tag (n_2)))) (PreH25 : ((node_tag (n_2)) <> 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
) \/
(
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (node_at M_post t2 n_2 )) (PreH6 : (store_type M_post t2 tr2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post (node_a (n)) a )) (PreH9 : (store_type M_post (node_b (n)) b )) (PreH10 : (store_type M_post (node_a (n_2)) a_2 )) (PreH11 : (store_type M_post (node_b (n_2)) b_2 )) (PreH12 : (retval = 0)) (PreH13 : (unify_rel a a_2 s s_post )) (PreH14 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH15 : (rc_valid M_post )) (PreH16 : (rc_preserves M M_post )) (PreH17 : (rc_reservations_same M M_post )) (PreH18 : (store_type M (node_b (n_2)) b_2 )) (PreH19 : (store_type M (node_a (n_2)) a_2 )) (PreH20 : (tr2 = (TApply (a_2) (b_2)))) (PreH21 : (store_type M (node_b (n)) b )) (PreH22 : (store_type M (node_a (n)) a )) (PreH23 : (tr1 = (TApply (a) (b)))) (PreH24 : ((node_tag (n)) = 2)) (PreH25 : ((node_tag (n)) <> 1)) (PreH26 : ((node_tag (n)) = (node_tag (n_2)))) (PreH27 : ((node_tag (n_2)) <> 3)) (PreH28 : ((node_tag (n_2)) <= 3)) (PreH29 : (0 <= (node_tag (n_2)))) (PreH30 : (node_at M t2 n_2 )) (PreH31 : ((node_tag (n)) <> 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t1 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (repr_rel_node s tr1 tr1 )) (PreH39 : (repr_rel_node s tr2 tr2 )) (PreH40 : (rc_capacity 2 M s t1 t2 )) (PreH41 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
).

Definition atype_unify2_partial_solve_wit_43_distinct_nodes_pure_split_goal_1 :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (node_at M_post t1 n )) (PreH5 : (node_at M_post t2 n_2 )) (PreH6 : (store_type M_post t2 tr2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post (node_a (n)) a )) (PreH9 : (store_type M_post (node_b (n)) b )) (PreH10 : (store_type M_post (node_a (n_2)) a_2 )) (PreH11 : (store_type M_post (node_b (n_2)) b_2 )) (PreH12 : (retval = 0)) (PreH13 : (unify_rel a a_2 s s_post )) (PreH14 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH15 : (rc_valid M_post )) (PreH16 : (rc_preserves M M_post )) (PreH17 : (rc_reservations_same M M_post )) (PreH18 : (store_type M (node_b (n_2)) b_2 )) (PreH19 : (store_type M (node_a (n_2)) a_2 )) (PreH20 : (tr2 = (TApply (a_2) (b_2)))) (PreH21 : (store_type M (node_b (n)) b )) (PreH22 : (store_type M (node_a (n)) a )) (PreH23 : (tr1 = (TApply (a) (b)))) (PreH24 : ((node_tag (n)) = 2)) (PreH25 : ((node_tag (n)) <> 1)) (PreH26 : ((node_tag (n)) = (node_tag (n_2)))) (PreH27 : ((node_tag (n_2)) <> 3)) (PreH28 : ((node_tag (n_2)) <= 3)) (PreH29 : (0 <= (node_tag (n_2)))) (PreH30 : (node_at M t2 n_2 )) (PreH31 : ((node_tag (n)) <> 3)) (PreH32 : ((node_tag (n)) <= 3)) (PreH33 : (0 <= (node_tag (n)))) (PreH34 : (node_at M t1 n )) (PreH35 : (rc_valid M )) (PreH36 : (store_type M t1 tr1 )) (PreH37 : (store_type M t2 tr2 )) (PreH38 : (repr_rel_node s tr1 tr1 )) (PreH39 : (repr_rel_node s tr2 tr2 )) (PreH40 : (rc_capacity 2 M s t1 t2 )) (PreH41 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((( &( "app_rand2" ) )) # Ptr  |-> (node_b (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  ((( &( "app_rand1" ) )) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
  **  ((( &( "r" ) )) # Int  |-> retval)
  **  ((( &( "app_tfn2" ) )) # Ptr  |-> (node_a (n_2)))
  **  ((( &( "app_tfn1" ) )) # Ptr  |-> (node_a (n)))
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
|--
  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
.

Definition atype_unify2_partial_solve_wit_43_distinct_nodes_aux :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (a: TypeTree) (b: TypeTree) (a_2: TypeTree) (b_2: TypeTree) (retval: Z) (M_post: RcState) (s_post: sol)  (PreH1 : (retval = 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) a )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) a_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval = 0)) (PreH11 : (unify_rel a a_2 s s_post )) (PreH12 : (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH13 : (rc_valid M_post )) (PreH14 : (rc_preserves M M_post )) (PreH15 : (rc_reservations_same M M_post )) (PreH16 : (store_type M (node_b (n_2)) b_2 )) (PreH17 : (store_type M (node_a (n_2)) a_2 )) (PreH18 : (tr2 = (TApply (a_2) (b_2)))) (PreH19 : (store_type M (node_b (n)) b )) (PreH20 : (store_type M (node_a (n)) a )) (PreH21 : (tr1 = (TApply (a) (b)))) (PreH22 : ((node_tag (n)) = 2)) (PreH23 : ((node_tag (n)) <> 1)) (PreH24 : ((node_tag (n)) = (node_tag (n_2)))) (PreH25 : ((node_tag (n_2)) <> 3)) (PreH26 : ((node_tag (n_2)) <= 3)) (PreH27 : (0 <= (node_tag (n_2)))) (PreH28 : (node_at M t2 n_2 )) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M t1 n )) (PreH33 : (rc_valid M )) (PreH34 : (store_type M t1 tr1 )) (PreH35 : (store_type M t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M s t1 t2 )) (PreH39 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n_2)))
  **  (store_world_missing M_post ((@cons TypeFieldKey) ((field_key (t2) (Payload1))) (((@cons TypeFieldKey) ((field_key (t1) (Payload1))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand")) # Ptr  |-> (node_b (n)))
  **  (store_solution M_post ( &( "res" ) ) s_post )
|--
  “ (rc_valid M_post ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (rc_capacity 0 M_post s_post (node_b (n)) (node_b (n_2)) ) ”
  &&  “ (retval = 0) ”
  &&  “ (node_at M_post t1 n ) ”
  &&  “ (node_at M_post t2 n_2 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post (node_a (n)) a ) ”
  &&  “ (store_type M_post (node_b (n)) b ) ”
  &&  “ (store_type M_post (node_a (n_2)) a_2 ) ”
  &&  “ (store_type M_post (node_b (n_2)) b_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (unify_rel a a_2 s s_post ) ”
  &&  “ (infer_result 0 M s (node_a (n)) (node_a (n_2)) retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  “ (store_type M (node_b (n_2)) b_2 ) ”
  &&  “ (store_type M (node_a (n_2)) a_2 ) ”
  &&  “ (tr2 = (TApply (a_2) (b_2))) ”
  &&  “ (store_type M (node_b (n)) b ) ”
  &&  “ (store_type M (node_a (n)) a ) ”
  &&  “ (tr1 = (TApply (a) (b))) ”
  &&  “ ((node_tag (n)) = 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post )
.

Definition atype_unify2_partial_solve_wit_43_distinct_nodes := atype_unify2_partial_solve_wit_43_distinct_nodes_pure -> atype_unify2_partial_solve_wit_43_distinct_nodes_aux.

Definition atype_unify2_partial_solve_wit_44_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) <> 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : ((node_tag (n)) <> 3)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <= 3)) (PreH6 : (0 <= (node_tag (n)))) (PreH7 : (node_at M t1 n )) (PreH8 : (rc_valid M )) (PreH9 : (store_type M t1 tr1 )) (PreH10 : (store_type M t2 tr2 )) (PreH11 : (repr_rel_node s tr1 tr1 )) (PreH12 : (repr_rel_node s tr2 tr2 )) (PreH13 : (rc_capacity 2 M s t1 t2 )) (PreH14 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))) )
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) = 0) ”
  &&  “ ((node_tag (n)) <> 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_45_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) <> 2)) (PreH2 : ((node_tag (n)) <> 1)) (PreH3 : ((node_tag (n)) = (node_tag (n_2)))) (PreH4 : ((node_tag (n_2)) <> 3)) (PreH5 : ((node_tag (n_2)) <= 3)) (PreH6 : (0 <= (node_tag (n_2)))) (PreH7 : (node_at M t2 n_2 )) (PreH8 : ((node_tag (n)) <> 3)) (PreH9 : ((node_tag (n)) <= 3)) (PreH10 : (0 <= (node_tag (n)))) (PreH11 : (node_at M t1 n )) (PreH12 : (rc_valid M )) (PreH13 : (store_type M t1 tr1 )) (PreH14 : (store_type M t2 tr2 )) (PreH15 : (repr_rel_node s tr1 tr1 )) (PreH16 : (repr_rel_node s tr2 tr2 )) (PreH17 : (rc_capacity 2 M s t1 t2 )) (PreH18 : (t1 <> t2)),
  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) = 0) ”
  &&  “ ((node_tag (n)) <> 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_46_same_node :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode)  (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M t1 n )) (PreH9 : (rc_valid M )) (PreH10 : (store_type M t1 tr1 )) (PreH11 : (store_type M t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M s t1 t2 )) (PreH15 : (t1 = t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) = 0) ”
  &&  “ ((node_tag (n)) <> 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 = t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))) )
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

Definition atype_unify2_partial_solve_wit_47_distinct_nodes :=
forall (M: RcState) (s: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode)  (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) = (node_tag (n_2)))) (PreH5 : ((node_tag (n_2)) <> 3)) (PreH6 : ((node_tag (n_2)) <= 3)) (PreH7 : (0 <= (node_tag (n_2)))) (PreH8 : (node_at M t2 n_2 )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M t1 n )) (PreH13 : (rc_valid M )) (PreH14 : (store_type M t1 tr1 )) (PreH15 : (store_type M t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (repr_rel_node s tr2 tr2 )) (PreH18 : (rc_capacity 2 M s t1 t2 )) (PreH19 : (t1 <> t2)),
  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))) )
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
|--
  “ ((node_tag (n)) = 0) ”
  &&  “ ((node_tag (n)) <> 2) ”
  &&  “ ((node_tag (n)) <> 1) ”
  &&  “ ((node_tag (n)) = (node_tag (n_2))) ”
  &&  “ ((node_tag (n_2)) <> 3) ”
  &&  “ ((node_tag (n_2)) <= 3) ”
  &&  “ (0 <= (node_tag (n_2))) ”
  &&  “ (node_at M t2 n_2 ) ”
  &&  “ ((node_tag (n)) <> 3) ”
  &&  “ ((node_tag (n)) <= 3) ”
  &&  “ (0 <= (node_tag (n))) ”
  &&  “ (node_at M t1 n ) ”
  &&  “ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (repr_rel_node s tr1 tr1 ) ”
  &&  “ (repr_rel_node s tr2 tr2 ) ”
  &&  “ (rc_capacity 2 M s t1 t2 ) ”
  &&  “ (t1 <> t2) ”
  &&  ((&((t2)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n_2)))
  **  (store_world_missing M ((@cons TypeFieldKey) ((field_key (t2) (Payload0))) (((@cons TypeFieldKey) ((field_key (t1) (Payload0))) (((@cons TypeFieldKey) ((field_key (t2) (Tag))) (((@cons TypeFieldKey) ((field_key (t1) (Tag))) ((@nil TypeFieldKey))))))))) )
  **  ((&((t1)  # "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name")) # Int  |-> (node_a (n)))
  **  ((&((t2)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n_2)))
  **  ((&((t1)  # "atype" ->ₛ "t")) # Int  |-> (node_tag (n)))
  **  (store_solution M ( &( "res" ) ) s )
.

(* Shallow FunAssertion specs for atype_unify. *)
Definition atype_unify_sig : FuncSig := ([ * struct "atype";  * struct "atype"], i32)%ctype.

Definition atype_unify_verify : naive_C_Rules.Spec atype_unify_sig :=
  fun F =>
ALL (M: RcState),
ALL (s: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (rc_capacity 0 M s t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (M_post: RcState)  (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s s_post ) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (rc_reservations_same M M_post ) ”
  &&  (store_world M_post )
  **  (store_solution M_post ( &( "res" ) ) s_post ))
  (EX (M_post_2: RcState)  (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 0 M s t1 t2 retval M_post_2 s_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (rc_reservations_same M M_post_2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.

Definition atype_unify_final : naive_C_Rules.Spec atype_unify_sig :=
  fun F =>
ALL (M: RcState),
ALL (s_pre: sol),
ALL (raw: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (sol_compress_to raw s_pre ) ”
  &&  “ (sol_finite s_pre ) ”
  &&  “ (sol_no_loop raw ) ”
  &&  “ (rc_capacity 0 M raw t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) raw )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol)  (M_post: RcState) ,
  “ (retval = 0) ”
  &&  “ (sol_correct_iter tr1 tr2 s_pre s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  (store_world M_post )
  **  (store_compressed_solution M_post ( &( "res" ) ) s_post ))
  (EX (s_post_2: sol)  (M_post_2: RcState) ,
  “ (retval <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
  F.

Definition atype_unify_verify_entail_final :=
forall (M: RcState) (s_pre: sol) (raw: sol) (tr1: TypeTree) (tr2: TypeTree) (t1: Z) (t2: Z) ,
  (“ (rc_valid M ) ”
  &&  “ (store_type M t1 tr1 ) ”
  &&  “ (store_type M t2 tr2 ) ”
  &&  “ (sol_compress_to raw s_pre ) ”
  &&  “ (sol_finite s_pre ) ”
  &&  “ (sol_no_loop raw ) ”
  &&  “ (rc_capacity 0 M raw t1 t2 ) ”
  &&  (store_world M )
  **  (store_solution M ( &( "res" ) ) raw ))
|--
EX (M_2: RcState) (s: sol) (tr1_2: TypeTree) (tr2_2: TypeTree) ,
  (“ (rc_valid M_2 ) ”
  &&  “ (store_type M_2 t1 tr1_2 ) ”
  &&  “ (store_type M_2 t2 tr2_2 ) ”
  &&  “ (rc_capacity 0 M_2 s t1 t2 ) ”
  &&  (store_world M_2 )
  **  (store_solution M_2 ( &( "res" ) ) s ))
  **
  (ALL (retval: Z),
(orp
  (EX (M_post_3: RcState)  (s_post_3: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1_2 tr2_2 s s_post_3 ) ”
  &&  “ (infer_result 0 M_2 s t1 t2 retval M_post_3 s_post_3 ) ”
  &&  “ (rc_valid M_post_3 ) ”
  &&  “ (rc_preserves M_2 M_post_3 ) ”
  &&  “ (rc_reservations_same M_2 M_post_3 ) ”
  &&  (store_world M_post_3 )
  **  (store_solution M_post_3 ( &( "res" ) ) s_post_3 ))
  (EX (M_post_4: RcState)  (s_post_4: sol) ,
  “ (retval <> 0) ”
  &&  “ (infer_result 0 M_2 s t1 t2 retval M_post_4 s_post_4 ) ”
  &&  “ (rc_valid M_post_4 ) ”
  &&  “ (rc_preserves M_2 M_post_4 ) ”
  &&  “ (rc_reservations_same M_2 M_post_4 ) ”
  &&  (store_world M_post_4 )
  **  (store_solution M_post_4 ( &( "res" ) ) s_post_4 )))
  -*
(orp
  (EX (s_post: sol)  (M_post: RcState) ,
  “ (retval = 0) ”
  &&  “ (sol_correct_iter tr1 tr2 s_pre s_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  “ (store_type M_post t1 tr1 ) ”
  &&  “ (store_type M_post t2 tr2 ) ”
  &&  (store_world M_post )
  **  (store_compressed_solution M_post ( &( "res" ) ) s_post ))
  (EX (s_post_2: sol)  (M_post_2: RcState) ,
  “ (retval <> 0) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M M_post_2 ) ”
  &&  “ (store_type M_post_2 t1 tr1 ) ”
  &&  “ (store_type M_post_2 t2 tr2 ) ”
  &&  (store_world M_post_2 )
  **  (store_solution M_post_2 ( &( "res" ) ) s_post_2 ))))
.

(* Shallow FunAssertion specs for copy_atype. *)
Definition copy_atype_sig : FuncSig := ([ * struct "atype"],  * struct "atype")%ctype.

Definition copy_atype_open_var : naive_C_Rules.Spec copy_atype_sig :=
  fun F =>
ALL (M: RcState),
ALL (p: Z),
ALL (v: Z),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  “ (node_at M p (Node (3) (v) (0)) ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M_post (payload_keys (p) ((Node (3) (v) (0)))) )))
  F.

Definition copy_atype_nonnull : naive_C_Rules.Spec copy_atype_sig :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (t <> 0) ”
  &&  “ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  (store_world M )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )))
  F.

Definition copy_atype_null : naive_C_Rules.Spec copy_atype_sig :=
  fun F =>
ALL (M: RcState),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  (“ (t = 0) ”
  &&  “ (rc_valid M ) ”
  &&  (store_world M )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  (store_world M_post )))
  F.

Definition copy_atype_nonnull_entail_open_var :=
forall (M: RcState) (p: Z) (v: Z) (t: Z) ,
  (“ (rc_valid M ) ”
  &&  “ (0 < (rc_count (M) (t))) ”
  &&  “ ((rc_count (M) (t)) < INT_MAX) ”
  &&  “ (node_at M p (Node (3) (v) (0)) ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) ))
|--
EX (M_2: RcState) ,
  (“ (t <> 0) ”
  &&  “ (rc_valid M_2 ) ”
  &&  “ (0 < (rc_count (M_2) (t))) ”
  &&  “ ((rc_count (M_2) (t)) < INT_MAX) ”
  &&  (store_world M_2 ))
  **
  (ALL (retval: Z),
  (EX (M_post_2: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M_2 t M_post_2 ) ”
  &&  “ (rc_valid M_post_2 ) ”
  &&  “ (rc_preserves M_2 M_post_2 ) ”
  &&  (store_world M_post_2 ))
  -*
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  ((&((p)  # "atype" ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M_post (payload_keys (p) ((Node (3) (v) (0)))) )))
.

Module Type VC_Correct.

Include typeinfer_rc_Strategy_Correct.

Axiom proof_of_copy_atype_safety_wit_1_nonnull : copy_atype_safety_wit_1_nonnull.
Axiom proof_of_copy_atype_safety_wit_2_null : copy_atype_safety_wit_2_null.
Axiom proof_of_copy_atype_safety_wit_3_nonnull : copy_atype_safety_wit_3_nonnull.
Axiom proof_of_copy_atype_safety_wit_4_null : copy_atype_safety_wit_4_null.
Axiom proof_of_copy_atype_safety_wit_5_nonnull : copy_atype_safety_wit_5_nonnull.
Axiom proof_of_copy_atype_safety_wit_6_nonnull : copy_atype_safety_wit_6_nonnull.
Axiom proof_of_copy_atype_return_wit_1_nonnull : copy_atype_return_wit_1_nonnull.
Axiom proof_of_copy_atype_return_wit_2_null : copy_atype_return_wit_2_null.
Axiom proof_of_copy_atype_partial_solve_wit_1_nonnull : copy_atype_partial_solve_wit_1_nonnull.
Axiom proof_of_free_atype_safety_wit_1_nonnull : free_atype_safety_wit_1_nonnull.
Axiom proof_of_free_atype_safety_wit_2_null : free_atype_safety_wit_2_null.
Axiom proof_of_free_atype_safety_wit_3_nonnull : free_atype_safety_wit_3_nonnull.
Axiom proof_of_free_atype_safety_wit_4_null : free_atype_safety_wit_4_null.
Axiom proof_of_free_atype_safety_wit_5_nonnull : free_atype_safety_wit_5_nonnull.
Axiom proof_of_free_atype_safety_wit_6_nonnull : free_atype_safety_wit_6_nonnull.
Axiom proof_of_free_atype_safety_wit_7_nonnull : free_atype_safety_wit_7_nonnull.
Axiom proof_of_free_atype_safety_wit_8_nonnull : free_atype_safety_wit_8_nonnull.
Axiom proof_of_free_atype_safety_wit_9_nonnull : free_atype_safety_wit_9_nonnull.
Axiom proof_of_free_atype_entail_wit_1_1_nonnull : free_atype_entail_wit_1_1_nonnull.
Axiom proof_of_free_atype_entail_wit_1_2_nonnull : free_atype_entail_wit_1_2_nonnull.
Axiom proof_of_free_atype_entail_wit_1_3_nonnull : free_atype_entail_wit_1_3_nonnull.
Axiom proof_of_free_atype_return_wit_1_null : free_atype_return_wit_1_null.
Axiom proof_of_free_atype_return_wit_2_nonnull : free_atype_return_wit_2_nonnull.
Axiom proof_of_free_atype_return_wit_3_nonnull : free_atype_return_wit_3_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_1_nonnull : free_atype_partial_solve_wit_1_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_2_nonnull : free_atype_partial_solve_wit_2_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_3_nonnull_pure : free_atype_partial_solve_wit_3_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_3_nonnull : free_atype_partial_solve_wit_3_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_4_nonnull_pure : free_atype_partial_solve_wit_4_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_4_nonnull : free_atype_partial_solve_wit_4_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_5_nonnull_pure : free_atype_partial_solve_wit_5_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_5_nonnull : free_atype_partial_solve_wit_5_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_6_nonnull_pure : free_atype_partial_solve_wit_6_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_6_nonnull : free_atype_partial_solve_wit_6_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_7_nonnull_pure : free_atype_partial_solve_wit_7_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_7_nonnull : free_atype_partial_solve_wit_7_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_8_nonnull_pure : free_atype_partial_solve_wit_8_nonnull_pure.
Axiom proof_of_free_atype_partial_solve_wit_8_nonnull : free_atype_partial_solve_wit_8_nonnull.
Axiom proof_of_free_atype_partial_solve_wit_9_nonnull : free_atype_partial_solve_wit_9_nonnull.
Axiom proof_of_free_atype_which_implies_wit_1 : free_atype_which_implies_wit_1.
Axiom proof_of_free_atype_which_implies_wit_2 : free_atype_which_implies_wit_2.
Axiom proof_of_atype_unify_safety_wit_1 : atype_unify_safety_wit_1.
Axiom proof_of_atype_unify_safety_wit_2 : atype_unify_safety_wit_2.
Axiom proof_of_atype_unify_safety_wit_3 : atype_unify_safety_wit_3.
Axiom proof_of_atype_unify_entail_wit_1_1 : atype_unify_entail_wit_1_1.
Axiom proof_of_atype_unify_entail_wit_1_2 : atype_unify_entail_wit_1_2.
Axiom proof_of_atype_unify_entail_wit_2_1 : atype_unify_entail_wit_2_1.
Axiom proof_of_atype_unify_entail_wit_2_2 : atype_unify_entail_wit_2_2.
Axiom proof_of_atype_unify_return_wit_1 : atype_unify_return_wit_1.
Axiom proof_of_atype_unify_return_wit_2 : atype_unify_return_wit_2.
Axiom proof_of_atype_unify_return_wit_3 : atype_unify_return_wit_3.
Axiom proof_of_atype_unify_return_wit_4 : atype_unify_return_wit_4.
Axiom proof_of_atype_unify_return_wit_5 : atype_unify_return_wit_5.
Axiom proof_of_atype_unify_return_wit_6 : atype_unify_return_wit_6.
Axiom proof_of_atype_unify_partial_solve_wit_1 : atype_unify_partial_solve_wit_1.
Axiom proof_of_atype_unify_partial_solve_wit_2 : atype_unify_partial_solve_wit_2.
Axiom proof_of_atype_unify_partial_solve_wit_3 : atype_unify_partial_solve_wit_3.
Axiom proof_of_atype_unify_partial_solve_wit_4_pure : atype_unify_partial_solve_wit_4_pure.
Axiom proof_of_atype_unify_partial_solve_wit_4 : atype_unify_partial_solve_wit_4.
Axiom proof_of_atype_unify_partial_solve_wit_5_pure : atype_unify_partial_solve_wit_5_pure.
Axiom proof_of_atype_unify_partial_solve_wit_5 : atype_unify_partial_solve_wit_5.
Axiom proof_of_atype_unify_partial_solve_wit_6_pure : atype_unify_partial_solve_wit_6_pure.
Axiom proof_of_atype_unify_partial_solve_wit_6 : atype_unify_partial_solve_wit_6.
Axiom proof_of_atype_unify_partial_solve_wit_7_pure : atype_unify_partial_solve_wit_7_pure.
Axiom proof_of_atype_unify_partial_solve_wit_7 : atype_unify_partial_solve_wit_7.
Axiom proof_of_atype_unify_partial_solve_wit_8_pure : atype_unify_partial_solve_wit_8_pure.
Axiom proof_of_atype_unify_partial_solve_wit_8 : atype_unify_partial_solve_wit_8.
Axiom proof_of_atype_unify_partial_solve_wit_9_pure : atype_unify_partial_solve_wit_9_pure.
Axiom proof_of_atype_unify_partial_solve_wit_9 : atype_unify_partial_solve_wit_9.
Axiom proof_of_atype_unify1_safety_wit_1 : atype_unify1_safety_wit_1.
Axiom proof_of_atype_unify1_safety_wit_2 : atype_unify1_safety_wit_2.
Axiom proof_of_atype_unify1_safety_wit_3 : atype_unify1_safety_wit_3.
Axiom proof_of_atype_unify1_entail_wit_1_1 : atype_unify1_entail_wit_1_1.
Axiom proof_of_atype_unify1_entail_wit_1_2 : atype_unify1_entail_wit_1_2.
Axiom proof_of_atype_unify1_entail_wit_2_1 : atype_unify1_entail_wit_2_1.
Axiom proof_of_atype_unify1_entail_wit_2_2 : atype_unify1_entail_wit_2_2.
Axiom proof_of_atype_unify1_return_wit_1 : atype_unify1_return_wit_1.
Axiom proof_of_atype_unify1_return_wit_2 : atype_unify1_return_wit_2.
Axiom proof_of_atype_unify1_return_wit_3 : atype_unify1_return_wit_3.
Axiom proof_of_atype_unify1_return_wit_4 : atype_unify1_return_wit_4.
Axiom proof_of_atype_unify1_return_wit_5 : atype_unify1_return_wit_5.
Axiom proof_of_atype_unify1_return_wit_6 : atype_unify1_return_wit_6.
Axiom proof_of_atype_unify1_partial_solve_wit_1 : atype_unify1_partial_solve_wit_1.
Axiom proof_of_atype_unify1_partial_solve_wit_2 : atype_unify1_partial_solve_wit_2.
Axiom proof_of_atype_unify1_partial_solve_wit_3 : atype_unify1_partial_solve_wit_3.
Axiom proof_of_atype_unify1_partial_solve_wit_4_pure : atype_unify1_partial_solve_wit_4_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_4 : atype_unify1_partial_solve_wit_4.
Axiom proof_of_atype_unify1_partial_solve_wit_5_pure : atype_unify1_partial_solve_wit_5_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_5 : atype_unify1_partial_solve_wit_5.
Axiom proof_of_atype_unify1_partial_solve_wit_6_pure : atype_unify1_partial_solve_wit_6_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_6 : atype_unify1_partial_solve_wit_6.
Axiom proof_of_atype_unify1_partial_solve_wit_7_pure : atype_unify1_partial_solve_wit_7_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_7 : atype_unify1_partial_solve_wit_7.
Axiom proof_of_atype_unify1_partial_solve_wit_8_pure : atype_unify1_partial_solve_wit_8_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_8 : atype_unify1_partial_solve_wit_8.
Axiom proof_of_atype_unify1_partial_solve_wit_9_pure : atype_unify1_partial_solve_wit_9_pure.
Axiom proof_of_atype_unify1_partial_solve_wit_9 : atype_unify1_partial_solve_wit_9.
Axiom proof_of_atype_unify2_safety_wit_1 : atype_unify2_safety_wit_1.
Axiom proof_of_atype_unify2_safety_wit_2_same_node : atype_unify2_safety_wit_2_same_node.
Axiom proof_of_atype_unify2_safety_wit_3_distinct_nodes : atype_unify2_safety_wit_3_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_4_same_node : atype_unify2_safety_wit_4_same_node.
Axiom proof_of_atype_unify2_safety_wit_5_distinct_nodes : atype_unify2_safety_wit_5_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_6_same_node : atype_unify2_safety_wit_6_same_node.
Axiom proof_of_atype_unify2_safety_wit_7_distinct_nodes : atype_unify2_safety_wit_7_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_8_same_node : atype_unify2_safety_wit_8_same_node.
Axiom proof_of_atype_unify2_safety_wit_9_distinct_nodes : atype_unify2_safety_wit_9_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_10_same_node : atype_unify2_safety_wit_10_same_node.
Axiom proof_of_atype_unify2_safety_wit_11_distinct_nodes : atype_unify2_safety_wit_11_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_12_same_node : atype_unify2_safety_wit_12_same_node.
Axiom proof_of_atype_unify2_safety_wit_13_distinct_nodes : atype_unify2_safety_wit_13_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_14_same_node : atype_unify2_safety_wit_14_same_node.
Axiom proof_of_atype_unify2_safety_wit_15_distinct_nodes : atype_unify2_safety_wit_15_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_16_distinct_nodes : atype_unify2_safety_wit_16_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_17_distinct_nodes : atype_unify2_safety_wit_17_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_18_distinct_nodes : atype_unify2_safety_wit_18_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_19_distinct_nodes : atype_unify2_safety_wit_19_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_20_distinct_nodes : atype_unify2_safety_wit_20_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_21_same_node : atype_unify2_safety_wit_21_same_node.
Axiom proof_of_atype_unify2_safety_wit_22_distinct_nodes : atype_unify2_safety_wit_22_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_23_distinct_nodes : atype_unify2_safety_wit_23_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_24_same_node : atype_unify2_safety_wit_24_same_node.
Axiom proof_of_atype_unify2_safety_wit_25_same_node : atype_unify2_safety_wit_25_same_node.
Axiom proof_of_atype_unify2_safety_wit_26_distinct_nodes : atype_unify2_safety_wit_26_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_27_distinct_nodes : atype_unify2_safety_wit_27_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_28_same_node : atype_unify2_safety_wit_28_same_node.
Axiom proof_of_atype_unify2_safety_wit_29_same_node : atype_unify2_safety_wit_29_same_node.
Axiom proof_of_atype_unify2_safety_wit_30_same_node : atype_unify2_safety_wit_30_same_node.
Axiom proof_of_atype_unify2_safety_wit_31_distinct_nodes : atype_unify2_safety_wit_31_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_32_same_node : atype_unify2_safety_wit_32_same_node.
Axiom proof_of_atype_unify2_safety_wit_33_same_node : atype_unify2_safety_wit_33_same_node.
Axiom proof_of_atype_unify2_safety_wit_34_distinct_nodes : atype_unify2_safety_wit_34_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_35_distinct_nodes : atype_unify2_safety_wit_35_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_36_same_node : atype_unify2_safety_wit_36_same_node.
Axiom proof_of_atype_unify2_safety_wit_37_same_node : atype_unify2_safety_wit_37_same_node.
Axiom proof_of_atype_unify2_safety_wit_38_distinct_nodes : atype_unify2_safety_wit_38_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_39_distinct_nodes : atype_unify2_safety_wit_39_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_40_same_node : atype_unify2_safety_wit_40_same_node.
Axiom proof_of_atype_unify2_safety_wit_41_distinct_nodes : atype_unify2_safety_wit_41_distinct_nodes.
Axiom proof_of_atype_unify2_safety_wit_42_distinct_nodes : atype_unify2_safety_wit_42_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_1_1_same_node : atype_unify2_entail_wit_1_1_same_node.
Axiom proof_of_atype_unify2_entail_wit_1_2_same_node : atype_unify2_entail_wit_1_2_same_node.
Axiom proof_of_atype_unify2_entail_wit_1_3_distinct_nodes : atype_unify2_entail_wit_1_3_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_1_4_distinct_nodes : atype_unify2_entail_wit_1_4_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_2_1_same_node : atype_unify2_entail_wit_2_1_same_node.
Axiom proof_of_atype_unify2_entail_wit_2_2_same_node : atype_unify2_entail_wit_2_2_same_node.
Axiom proof_of_atype_unify2_entail_wit_2_3_distinct_nodes : atype_unify2_entail_wit_2_3_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_2_4_distinct_nodes : atype_unify2_entail_wit_2_4_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_3_1_distinct_nodes : atype_unify2_entail_wit_3_1_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_3_2_distinct_nodes : atype_unify2_entail_wit_3_2_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_4_1_distinct_nodes : atype_unify2_entail_wit_4_1_distinct_nodes.
Axiom proof_of_atype_unify2_entail_wit_4_2_distinct_nodes : atype_unify2_entail_wit_4_2_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_1_distinct_nodes : atype_unify2_return_wit_1_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_2_same_node : atype_unify2_return_wit_2_same_node.
Axiom proof_of_atype_unify2_return_wit_3_distinct_nodes : atype_unify2_return_wit_3_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_4_same_node : atype_unify2_return_wit_4_same_node.
Axiom proof_of_atype_unify2_return_wit_5_same_node : atype_unify2_return_wit_5_same_node.
Axiom proof_of_atype_unify2_return_wit_6_distinct_nodes : atype_unify2_return_wit_6_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_7_distinct_nodes : atype_unify2_return_wit_7_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_8_same_node : atype_unify2_return_wit_8_same_node.
Axiom proof_of_atype_unify2_return_wit_9_distinct_nodes : atype_unify2_return_wit_9_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_10_distinct_nodes : atype_unify2_return_wit_10_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_11_distinct_nodes : atype_unify2_return_wit_11_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_12_same_node : atype_unify2_return_wit_12_same_node.
Axiom proof_of_atype_unify2_return_wit_13_same_node : atype_unify2_return_wit_13_same_node.
Axiom proof_of_atype_unify2_return_wit_14_distinct_nodes : atype_unify2_return_wit_14_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_15_same_node : atype_unify2_return_wit_15_same_node.
Axiom proof_of_atype_unify2_return_wit_16_distinct_nodes : atype_unify2_return_wit_16_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_17_distinct_nodes : atype_unify2_return_wit_17_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_18_distinct_nodes : atype_unify2_return_wit_18_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_19_same_node : atype_unify2_return_wit_19_same_node.
Axiom proof_of_atype_unify2_return_wit_20_distinct_nodes : atype_unify2_return_wit_20_distinct_nodes.
Axiom proof_of_atype_unify2_return_wit_21_same_node : atype_unify2_return_wit_21_same_node.
Axiom proof_of_atype_unify2_return_wit_22_distinct_nodes : atype_unify2_return_wit_22_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_1_same_node : atype_unify2_partial_solve_wit_1_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_2_distinct_nodes : atype_unify2_partial_solve_wit_2_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_3_same_node : atype_unify2_partial_solve_wit_3_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_4_same_node : atype_unify2_partial_solve_wit_4_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_5_distinct_nodes : atype_unify2_partial_solve_wit_5_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_6_distinct_nodes : atype_unify2_partial_solve_wit_6_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_7_same_node_pure : atype_unify2_partial_solve_wit_7_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_7_same_node : atype_unify2_partial_solve_wit_7_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure : atype_unify2_partial_solve_wit_8_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes : atype_unify2_partial_solve_wit_8_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_9_same_node_pure : atype_unify2_partial_solve_wit_9_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_9_same_node : atype_unify2_partial_solve_wit_9_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure : atype_unify2_partial_solve_wit_10_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes : atype_unify2_partial_solve_wit_10_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_11_same_node : atype_unify2_partial_solve_wit_11_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_12_distinct_nodes : atype_unify2_partial_solve_wit_12_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_13_distinct_nodes : atype_unify2_partial_solve_wit_13_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_14_distinct_nodes : atype_unify2_partial_solve_wit_14_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure : atype_unify2_partial_solve_wit_15_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes : atype_unify2_partial_solve_wit_15_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure : atype_unify2_partial_solve_wit_16_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes : atype_unify2_partial_solve_wit_16_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_17_same_node : atype_unify2_partial_solve_wit_17_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_18_same_node : atype_unify2_partial_solve_wit_18_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_19_same_node : atype_unify2_partial_solve_wit_19_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_20_distinct_nodes : atype_unify2_partial_solve_wit_20_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_21_same_node : atype_unify2_partial_solve_wit_21_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_22_distinct_nodes : atype_unify2_partial_solve_wit_22_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_23_same_node : atype_unify2_partial_solve_wit_23_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_24_distinct_nodes_pure : atype_unify2_partial_solve_wit_24_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_24_distinct_nodes : atype_unify2_partial_solve_wit_24_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_25_same_node_pure : atype_unify2_partial_solve_wit_25_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_25_same_node : atype_unify2_partial_solve_wit_25_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_26_distinct_nodes : atype_unify2_partial_solve_wit_26_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_27_same_node : atype_unify2_partial_solve_wit_27_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_28_distinct_nodes : atype_unify2_partial_solve_wit_28_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_29_same_node : atype_unify2_partial_solve_wit_29_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_30_distinct_nodes_pure : atype_unify2_partial_solve_wit_30_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_30_distinct_nodes : atype_unify2_partial_solve_wit_30_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_31_same_node_pure : atype_unify2_partial_solve_wit_31_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_31_same_node : atype_unify2_partial_solve_wit_31_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_32_same_node : atype_unify2_partial_solve_wit_32_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_33_distinct_nodes : atype_unify2_partial_solve_wit_33_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_34_same_node : atype_unify2_partial_solve_wit_34_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_35_distinct_nodes : atype_unify2_partial_solve_wit_35_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_36_same_node_pure : atype_unify2_partial_solve_wit_36_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_36_same_node : atype_unify2_partial_solve_wit_36_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_37_distinct_nodes_pure : atype_unify2_partial_solve_wit_37_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_37_distinct_nodes : atype_unify2_partial_solve_wit_37_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_38_same_node : atype_unify2_partial_solve_wit_38_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_39_distinct_nodes : atype_unify2_partial_solve_wit_39_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_40_same_node : atype_unify2_partial_solve_wit_40_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_41_distinct_nodes : atype_unify2_partial_solve_wit_41_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_42_same_node_pure : atype_unify2_partial_solve_wit_42_same_node_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_42_same_node : atype_unify2_partial_solve_wit_42_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_43_distinct_nodes_pure : atype_unify2_partial_solve_wit_43_distinct_nodes_pure.
Axiom proof_of_atype_unify2_partial_solve_wit_43_distinct_nodes : atype_unify2_partial_solve_wit_43_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_44_same_node : atype_unify2_partial_solve_wit_44_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_45_distinct_nodes : atype_unify2_partial_solve_wit_45_distinct_nodes.
Axiom proof_of_atype_unify2_partial_solve_wit_46_same_node : atype_unify2_partial_solve_wit_46_same_node.
Axiom proof_of_atype_unify2_partial_solve_wit_47_distinct_nodes : atype_unify2_partial_solve_wit_47_distinct_nodes.
Axiom proof_of_atype_unify_verify_entail_final : atype_unify_verify_entail_final.
Axiom proof_of_copy_atype_nonnull_entail_open_var : copy_atype_nonnull_entail_open_var.

End VC_Correct.
