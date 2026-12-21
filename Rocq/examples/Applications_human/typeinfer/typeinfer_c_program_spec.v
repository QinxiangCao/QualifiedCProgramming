From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.typeinfer Require Export typeinfer_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer.typeinfer_lib.
Module Export ProgramPredicates := typeinfer_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module atype_unify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition verify : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s_pre s_post ) ”
  &&  (store_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.
Definition final : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_compressed_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (sol_correct_iter tr1 tr2 s_pre s_post ) ”
  &&  (store_compressed_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.
End WithCEnv.
End atype_unify.
Module atype_unify2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
ALL (tr1_prev: TypeTree),
ALL (tr2_prev: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (repr_rel_node s_pre tr1_prev tr1 ) ”
  &&  “ (repr_rel_node s_pre tr2_prev tr2 ) ”
  &&  (store_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1_prev tr2_prev s_pre s_post ) ”
  &&  (store_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.
End WithCEnv.
End atype_unify2.
Module atype_unify1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "atype";  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
ALL (tr1_prev: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  (“ (repr_rel_node s_pre tr1_prev tr1 ) ”
  &&  (store_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1_prev tr2 s_pre s_post ) ”
  &&  (store_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.
End WithCEnv.
End atype_unify1.
Module atype_repr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "atype")%ctype :=
  fun F =>
ALL (s: sol),
ALL (tr: TypeTree),
HoareFun ([i32],  * struct "atype")%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (solution_at s n tr ) ”
  &&  (store_solution ( &( "res" ) ) s )))
  (fun n retval =>
  (EX (tr_repr: TypeTree) ,
  “ (repr_rel_node s (TVar (n)) tr_repr ) ”
  &&  (store_type retval tr_repr )
  **  (store_solution ( &( "res" ) ) s )))
  F.
End WithCEnv.
End atype_repr.
Module type_var_occur.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "atype"], i32)%ctype :=
  fun F =>
ALL (s: sol),
ALL (tr: TypeTree),
HoareFun ([i32;  * struct "atype"], i32)%ctype
  (fun '((_ as v), (_ as t)) =>
  (“ (0 <= v) ”
  &&  “ (v < 100) ”
  &&  (store_type t tr )
  **  (store_solution ( &( "res" ) ) s )))
  (fun '((_ as v), (_ as t)) retval =>
(orp
  (“ (retval <> 0) ”
  &&  (store_type t tr )
  **  (store_solution ( &( "res" ) ) s ))
  (“ (retval = 0) ”
  &&  “ (not_occur_final s v tr ) ”
  &&  (store_type t tr )
  **  (store_solution ( &( "res" ) ) s ))))
  F.
End WithCEnv.
End type_var_occur.
Module free_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "atype"], void)%ctype :=
  fun F =>
ALL (tr: TypeTree),
HoareFun ([ * struct "atype"], void)%ctype
  (fun t =>
  ((store_type t tr )))
  (fun t (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_atype.
Module copy_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "atype"],  * struct "atype")%ctype :=
  fun F =>
ALL (tr: TypeTree),
HoareFun ([ * struct "atype"],  * struct "atype")%ctype
  (fun t =>
  ((store_type t tr )))
  (fun t retval =>
  ((store_type t tr )
  **  (store_type retval tr )))
  F.
End WithCEnv.
End copy_atype.
Module add_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "atype"], void)%ctype :=
  fun F =>
ALL (s: sol),
ALL (tr: TypeTree),
HoareFun ([i32;  * struct "atype"], void)%ctype
  (fun '((_ as n), (_ as t)) =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  “ (not_occur_final s n tr ) ”
  &&  (store_type t tr )
  **  (store_solution ( &( "res" ) ) s )))
  (fun '((_ as n), (_ as t)) (_ : unit) =>
  (EX (s_post: sol) ,
  “ ((sol_update (s) (n) (tr)) = s_post) ”
  &&  (store_solution ( &( "res" ) ) s_post )))
  F.
End WithCEnv.
End add_map.
Module get_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "atype")%ctype :=
  fun F =>
ALL (s: sol),
HoareFun ([i32],  * struct "atype")%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n < 100) ”
  &&  (store_solution ( &( "res" ) ) s )))
  (fun n retval =>
  (EX (tr: (@option TypeTree)) ,
  (store_solution_aux ( &( "res" ) ) s n retval tr )))
  F.
End WithCEnv.
End get_map.
End Specs.

Module FnPtrSpec.
Module atype_unify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition verify : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.verify.
Definition final : Assertion :=
  func_ptr_spec ( &( "atype_unify" ) ) Specs.atype_unify.final.
End WithCEnv.
End atype_unify.
Module atype_unify2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify2" ) ) Specs.atype_unify2.default.
End WithCEnv.
End atype_unify2.
Module atype_unify1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_unify1" ) ) Specs.atype_unify1.default.
End WithCEnv.
End atype_unify1.
Module atype_repr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "atype_repr" ) ) Specs.atype_repr.default.
End WithCEnv.
End atype_repr.
Module type_var_occur.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "type_var_occur" ) ) Specs.type_var_occur.default.
End WithCEnv.
End type_var_occur.
Module free_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_atype" ) ) Specs.free_atype.default.
End WithCEnv.
End free_atype.
Module copy_atype.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_atype" ) ) Specs.copy_atype.default.
End WithCEnv.
End copy_atype.
Module add_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_map" ) ) Specs.add_map.default.
End WithCEnv.
End add_map.
Module get_map.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_map" ) ) Specs.get_map.default.
End WithCEnv.
End get_map.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_tool_S4 : @RecordLayoutAnonymous_tool_S4 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S3 : @RecordLayoutAnonymous_tool_S3 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S2 : @RecordLayoutAnonymous_tool_S2 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_S1 : @RecordLayoutAnonymous_tool_S1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutatype : @RecordLayoutatype CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_tool_U1 : @RecordLayoutAnonymous_tool_U1 CEnv typeinfer_c_program.ProgramArch.pointer_model}.
Definition atype_unify_sig : FuncSig := ([ * struct "atype";  * struct "atype"], i32)%ctype.

Definition atype_unify_verify : naive_C_Rules.Spec atype_unify_sig :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (unify_rel tr1 tr2 s_pre s_post ) ”
  &&  (store_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.

Definition atype_unify_final : naive_C_Rules.Spec atype_unify_sig :=
  fun F =>
ALL (s_pre: sol),
ALL (tr1: TypeTree),
ALL (tr2: TypeTree),
HoareFun ([ * struct "atype";  * struct "atype"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_compressed_solution ( &( "res" ) ) s_pre )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
(orp
  (EX (s_post: sol) ,
  “ (retval = 0) ”
  &&  “ (sol_correct_iter tr1 tr2 s_pre s_post ) ”
  &&  (store_compressed_solution ( &( "res" ) ) s_post )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))
  (EX (s_post_2: sol) ,
  “ (retval <> 0) ”
  &&  (store_solution ( &( "res" ) ) s_post_2 )
  **  (store_type t1 tr1 )
  **  (store_type t2 tr2 ))))
  F.

End NamedFunctionSpecs.
