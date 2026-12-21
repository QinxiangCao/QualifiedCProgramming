From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.typeinfer_rc Require Export typeinfer_rc_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Module Export ProgramPredicates := typeinfer_rc_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module atype_unify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End atype_unify.
Module atype_unify2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End atype_unify2.
Module atype_unify1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End atype_unify1.
Module atype_repr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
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
End WithCEnv.
End atype_repr.
Module type_var_occur.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s )))
  (fun '((_ as v), (_ as t)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (not_occur_final s v tr ) ”
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )
  **  (store_solution M ( &( "res" ) ) s ))))
  F.
End WithCEnv.
End type_var_occur.
Module free_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End free_atype.
Module copy_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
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
End WithCEnv.
End copy_atype.
Module add_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
  **  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> n)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (n) (0)))) )))
  (fun '((_ as n), (_ as t)) (_ : unit) =>
  (“ (store_type M t tr ) ”
  &&  “ (rc_valid (rc_publish (M) (t)) ) ”
  &&  “ (rc_preserves M_old (rc_publish (M) (t)) ) ”
  &&  “ (rc_reservations_same M_old (rc_publish (M) (t)) ) ”
  &&  (store_world (rc_publish (M) (t)) )
  **  (store_solution (rc_publish (M) (t)) ( &( "res" ) ) (sol_update (s) (n) (tr)) )))
  F.
End WithCEnv.
End add_map.
Module get_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End get_map.
Module free_atype_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "atype"], void)%ctype :=
  fun F =>
ALL (n: TypeNode),
HoareFun ([ * struct "atype"], void)%ctype
  (fun t =>
  (((&(((RE_const (t) (FET_struct "atype"))) ->ₛ "refcnt")) # Int  |-> 0)
  **  (store_node_payload t n )))
  (fun t (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_atype_node.
End Specs.

Module FnPtrSpec.
Module atype_unify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition verify : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.verify.
Definition final : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.final.
End WithCEnv.
End atype_unify.
Module atype_unify2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify2" ) ) Specs.atype_unify2.default.
End WithCEnv.
End atype_unify2.
Module atype_unify1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify1" ) ) Specs.atype_unify1.default.
End WithCEnv.
End atype_unify1.
Module atype_repr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_repr" ) ) Specs.atype_repr.default.
End WithCEnv.
End atype_repr.
Module type_var_occur.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "type_var_occur" ) ) Specs.type_var_occur.default.
End WithCEnv.
End type_var_occur.
Module free_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition nonnull : Assertion :=
  func_ptr_spec ( &( "free_atype" ) ) Specs.free_atype.nonnull.
Definition null : Assertion :=
  func_ptr_spec ( &( "free_atype" ) ) Specs.free_atype.null.
End WithCEnv.
End free_atype.
Module copy_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition open_var : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.open_var.
Definition nonnull : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.nonnull.
Definition null : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.null.
End WithCEnv.
End copy_atype.
Module add_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_map" ) ) Specs.add_map.default.
End WithCEnv.
End add_map.
Module get_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_map" ) ) Specs.get_map.default.
End WithCEnv.
End get_map.
Module free_atype_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_atype_node" ) ) Specs.free_atype_node.default.
End WithCEnv.
End free_atype_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S4 : @RecordLayoutAnonymous_typeinfer_rc_S4 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S3 : @RecordLayoutAnonymous_typeinfer_rc_S3 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S2 : @RecordLayoutAnonymous_typeinfer_rc_S2 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_S1 : @RecordLayoutAnonymous_typeinfer_rc_S1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_typeinfer_rc_U1 : @RecordLayoutAnonymous_typeinfer_rc_U1 CEnv typeinfer_rc_c_program.ProgramArch.pointer_model}.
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
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
  **  (store_world_missing M (payload_keys (p) ((Node (3) (v) (0)))) )))
  (fun t retval =>
  (EX (M_post: RcState) ,
  “ (retval = t) ”
  &&  “ (retain_rel M t M_post ) ”
  &&  “ (rc_valid M_post ) ”
  &&  “ (rc_preserves M M_post ) ”
  &&  ((&(((RE_const (p) (FET_struct "atype"))) ->ₛ "d" .ₛ "VAR" .ₛ "name")) # Int  |-> v)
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

End NamedFunctionSpecs.
