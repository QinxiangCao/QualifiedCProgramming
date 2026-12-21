From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export solver_qcp_internal_h_program.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Module Export ProgramPredicates := solver_qcp_internal_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype :=
  fun F_2 =>
ALL (levels_ptr: Z),
ALL (wl: Z),
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (A_inst: (@list literal)),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], void)%ctype
  (fun s =>
  ((solver_reducedb_pre_at s levels_ptr n F A_arr A_inst M wl )))
  (fun s (_ : unit) =>
  ((solver_reducedb_post_at s levels_ptr n F A_arr A_inst M wl )))
  F_2.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"],  * struct "clause_t")%ctype :=
  fun F_2 =>
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (K: solver_propagation_context),
ALL (M0: msolver),
ALL (assigns_entry: Z),
ALL (levels_entry: Z),
ALL (wlists_entry: Z),
HoareFun ([ * struct "solver_t"],  * struct "clause_t")%ctype
  (fun s =>
  (“ (solver_propagation_inv n F A_arr K M0 ) ”
  &&  “ (msolver_seed_shadow M0 ) ”
  &&  (solver_rep_assigns_levels_at s M0 assigns_entry levels_entry wlists_entry )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  (fun s retval =>
(orp
  (EX (propagation_result: msolver) ,
  “ (retval = 0) ”
  &&  “ (solver_propagation_inv n F A_arr K propagation_result ) ”
  &&  “ (propagation_caller_frame M0 propagation_result ) ”
  &&  “ (minisat_propagation_reuse_live M0 propagation_result ) ”
  &&  “ (msolver_seed_shadow propagation_result ) ”
  &&  “ ((mt_qhead ((ms_core (propagation_result)))) = (ms_qtail (propagation_result))) ”
  &&  (solver_rep_assigns_levels_at s propagation_result assigns_entry levels_entry wlists_entry )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1))
  (EX (propagation_result_2: msolver)  (result_focus: Z)  (result_clause: clause) ,
  “ (retval <> 0) ”
  &&  “ ((mt_qhead ((ms_core (M0)))) < (ms_qtail (M0))) ”
  &&  “ (propagation_cancel_ready n F A_arr K propagation_result_2 result_focus ) ”
  &&  “ (propagation_caller_frame M0 propagation_result_2 ) ”
  &&  “ ((minisat_base_watch_completed M0 ) -> (minisat_watch_conflict_ready n propagation_result_2 )) ”
  &&  “ (minisat_resident_false_clause propagation_result_2 ) ”
  &&  “ (msolver_seed_shadow propagation_result_2 ) ”
  &&  “ (propagation_conflict_cert n F propagation_result_2 result_clause ) ”
  &&  “ (conflict_ptr_denotes propagation_result_2 retval result_clause ) ”
  &&  (solver_rep_assigns_levels_at s propagation_result_2 assigns_entry levels_entry wlists_entry )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1))))
  F_2.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t";  * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (anz_n: Z),
ALL (anz_F: cnf),
ALL (anz_A_arr: (@list literal)),
ALL (K: solver_propagation_context),
ALL (M: msolver),
ALL (anz_focus: Z),
ALL (C: clause),
ALL (levels_ptr: Z),
ALL (anz_wl: Z),
HoareFun ([ * struct "solver_t";  * struct "clause_t";  * struct "veci_t"], void)%ctype
  (fun '((_ as s), ((_ as c), (_ as learnt))) =>
  ((solver_analyze_pre s c learnt levels_ptr anz_n anz_F anz_A_arr K M anz_focus C anz_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as c), (_ as learnt))) (_ : unit) =>
  ((solver_analyze_post s learnt levels_ptr anz_n anz_F anz_A_arr K M anz_focus anz_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  F.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32;  * struct "clause_t"], i32)%ctype :=
  fun F =>
ALL (asg: Z),
ALL (lvl: Z),
ALL (n: Z),
ALL (cap: Z),
ALL (qtail: Z),
ALL (l0: Z),
ALL (assigns: (@list Z)),
ALL (levels0: (@list Z)),
ALL (reasons0: (@list Z)),
ALL (trail: (@list Z)),
ALL (lim: (@list Z)),
HoareFun ([ * struct "solver_t"; i32;  * struct "clause_t"], i32)%ctype
  (fun '((_ as s), ((_ as l), (_ as reason))) =>
  (“ (l = l0) ”
  &&  “ (enqueue_input n l0 qtail assigns levels0 reasons0 trail ) ”
  &&  (enqueue_state_at s asg lvl n cap qtail assigns levels0 reasons0 trail lim )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  (fun '((_ as s), ((_ as l), (_ as reason))) retval =>
  ((enqueue_post_at s asg lvl l0 reason n cap qtail retval assigns levels0 reasons0 trail lim )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  F.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], i8)%ctype :=
  fun F =>
ALL (n: Z),
ALL (clause_words: (@list Z)),
ALL (assigns0: (@list Z)),
ALL (is_learnt: bool),
ALL (assigns_ptr: Z),
HoareFun ([ * struct "solver_t";  * struct "clause_t"], i8)%ctype
  (fun '((_ as s), (_ as c)) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (assigns0)) = n) ”
  &&  “ ((@Forall Z) lbool_cell assigns0 ) ”
  &&  “ ((@Forall Z) (lit_wf_c (n)) clause_words ) ”
  &&  “ (0 < c) ”
  &&  “ ((c % ( 2 ) ) = 0) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (((clause_hdr_addr (c))) # Int  |-> (clause_hdr_word (is_learnt) (((@Zlength Z) (clause_words)))))
  **  (activity_state c is_learnt ((@Zlength Z) (clause_words)) )
  **  (IntArray.seg (clause_lits_addr (c)) 0 ((@Zlength Z) (clause_words)) clause_words )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "trail_lim") z_nil )
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))))
  (fun '((_ as s), (_ as c)) retval =>
  (“ (clause_simplify_result clause_words assigns0 retval ) ”
  &&  “ (0 < c) ”
  &&  “ ((c % ( 2 ) ) = 0) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (((clause_hdr_addr (c))) # Int  |-> (clause_hdr_word (is_learnt) (((@Zlength Z) (clause_words)))))
  **  (activity_state c is_learnt ((@Zlength Z) (clause_words)) )
  **  (IntArray.seg (clause_lits_addr (c)) 0 ((@Zlength Z) (clause_words)) clause_words )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "trail_lim") z_nil )
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))))
  F.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (cap: Z),
ALL (wl: Z),
ALL (reasons_ptr: Z),
ALL (wm: (@list (@list Z))),
ALL (is_learnt: bool),
ALL (clause_words: (@list Z)),
ALL (stats0: (@list Z)),
ALL (reasons0: (@list Z)),
HoareFun ([ * struct "solver_t";  * struct "clause_t"], void)%ctype
  (fun '((_ as s), (_ as c)) =>
  ((clause_remove_pre s c n cap wl reasons_ptr wm is_learnt clause_words stats0 reasons0 )))
  (fun '((_ as s), (_ as c)) (_ : unit) =>
  ((clause_remove_post s c n cap wl reasons_ptr wm clause_words stats0 reasons0 )))
  F.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition clause_new_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32; i32],  * struct "clause_t")%ctype :=
  fun F =>
ALL (lvl: Z),
ALL (cn_n: Z),
ALL (cn_F: cnf),
ALL (cn_A_arr: (@list literal)),
ALL (cn_A_inst: (@list literal)),
ALL (cn_M: msolver),
ALL (cn_words: (@list Z)),
ALL (cn_sel: Z),
ALL (cn_wl: Z),
ALL (cn_root: Z),
HoareFun ([ * struct "solver_t";  * i32;  * i32; i32],  * struct "clause_t")%ctype
  (fun '((_ as s), ((_ as begin), ((_ as endvar), (_ as learnt)))) =>
  (“ (learnt = cn_sel) ”
  &&  “ (0 <= cn_sel) ”
  &&  “ (cn_sel <= 1) ”
  &&  “ (endvar = (begin + (((@Zlength Z) (cn_words)) * sizeof(INT)))) ”
  &&  “ (2 <= ((@Zlength Z) (cn_words))) ”
  &&  “ (((2 * ((@Zlength Z) (cn_words)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((@Forall Z) (lit_wf_c (cn_n)) cn_words ) ”
  &&  “ ((@NoDup Z) ((@map Z Z) (lit_var_c) (cn_words)) ) ”
  &&  “ (clause_install_pending_cert cn_n cn_F (msolver_set_root (cn_M) (cn_root)) cn_words (solver_selected_is_learnt (cn_sel)) ) ”
  &&  “ (solver_shape cn_M ) ”
  &&  “ (solver_support_inv cn_n cn_F cn_A_arr cn_A_inst cn_root cn_M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (cn_M)) = 0) ”
  &&  “ (msolver_seed_shadow cn_M ) ”
  &&  (solver_rep_levels_wl_at s cn_M cn_wl lvl )
  **  (IntArray.seg begin 0 ((@Zlength Z) (cn_words)) cn_words )))
  (fun '((_ as s), ((_ as begin), ((_ as endvar), (_ as learnt)))) retval =>
  ((clause_new_pending_at_root s begin lvl cn_n cn_F cn_A_arr cn_A_inst cn_M cn_words retval cn_sel cn_wl cn_root )))
  F.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype :=
  fun F =>
ALL (cla_inc0: fp32),
ALL (cla_decay0: fp32),
HoareFun ([ * struct "solver_t"], void)%ctype
  (fun s =>
  (“ (msat_fp32_nonnegative cla_inc0 ) ”
  &&  “ (msat_fp32_positive_finite cla_decay0 ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_inc")) # Float  |-> cla_inc0)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_decay")) # Float  |-> cla_decay0)))
  (fun s (_ : unit) =>
  (EX (cla_inc1: fp32) ,
  “ (msat_fp32_nonnegative cla_inc1 ) ”
  &&  “ (msat_fp32_positive_finite cla_decay0 ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_inc")) # Float  |-> cla_inc1)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_decay")) # Float  |-> cla_decay0)))
  F.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype :=
  fun F =>
ALL (db: dbmap),
ALL (cla_inc0: fp32),
HoareFun ([ * struct "solver_t";  * struct "clause_t"], void)%ctype
  (fun '((_ as s), (_ as c)) =>
  (“ (learnt_db db ) ”
  &&  “ ((@In Z) c (db_words (db)) ) ”
  &&  “ (msat_fp32_nonnegative cla_inc0 ) ”
  &&  (Vecp.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "learnts") (db_words (db)) )
  **  (clause_db_rep db )
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_inc")) # Float  |-> cla_inc0)))
  (fun '((_ as s), (_ as c)) (_ : unit) =>
  (EX (cla_inc1: fp32) ,
  “ (msat_fp32_nonnegative cla_inc1 ) ”
  &&  (Vecp.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "learnts") (db_words (db)) )
  **  (clause_db_rep db )
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "cla_inc")) # Float  |-> cla_inc1)))
  F.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype :=
  fun F =>
ALL (var_inc0: fp64),
ALL (var_decay0: fp64),
HoareFun ([ * struct "solver_t"], void)%ctype
  (fun s =>
  (((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_inc")) # Double  |-> var_inc0)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_decay")) # Double  |-> var_decay0)))
  (fun s (_ : unit) =>
  (EX (var_inc1: fp64) ,
  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_inc")) # Double  |-> var_inc1)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_decay")) # Double  |-> var_decay0)))
  F.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (heap0: (@list Z)),
ALL (orderpos0: (@list Z)),
ALL (activity0: (@list fp64)),
ALL (orderpos_ptr: Z),
ALL (activity_ptr: Z),
ALL (var_inc0: fp64),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as v)) =>
  (“ (order_heap_wf n heap0 orderpos0 ) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (((@Zlength fp64) (activity0)) = n) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos0 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap0 )
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_inc")) # Double  |-> var_inc0)))
  (fun '((_ as s), (_ as v)) (_ : unit) =>
  (EX (heap1: (@list Z))  (orderpos1: (@list Z))  (activity1: (@list fp64))  (var_inc1: fp64) ,
  “ (order_heap_wf n heap1 orderpos1 ) ”
  &&  “ ((@Permutation Z) heap0 heap1 ) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> ((((@Znth Z) (u) (orderpos0) ((-1))) = (-1)) -> (((@Znth Z) (u) (orderpos1) ((-1))) = (-1)))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> ((((@Znth Z) (u) (orderpos1) ((-1))) = (-1)) -> (((@Znth Z) (u) (orderpos0) ((-1))) = (-1)))) ”
  &&  “ (((@Zlength fp64) (activity1)) = n) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos1 )
  **  (DoubleArray.seg activity_ptr 0 n activity1 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap1 )
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "var_inc")) # Double  |-> var_inc1)))
  F.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; (CT_basic CT_float)], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (heap0: (@list Z)),
ALL (orderpos0: (@list Z)),
ALL (assigns0: (@list Z)),
ALL (trail0: (@list Z)),
ALL (activity0: (@list fp64)),
ALL (qhead: Z),
ALL (orderpos_ptr: Z),
ALL (assigns_ptr: Z),
ALL (activity_ptr: Z),
ALL (seed_value: fp64),
ALL (seed_shadow: Z),
HoareFun ([ * struct "solver_t"; (CT_basic CT_float)], i32)%ctype
  (fun '((_ as s), (_ as random_var_freq)) =>
  (“ (order_select_pre n heap0 orderpos0 assigns0 trail0 qhead ) ”
  &&  “ (((@Zlength fp64) (activity0)) = n) ”
  &&  “ (fp64_eq seed_value (Z_to_fp64 (seed_shadow))) ”
  &&  “ (1 <= seed_shadow) ”
  &&  “ (seed_shadow <= 2147483646) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "random_seed")) # Double  |-> seed_value)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos0 )
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap0 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))))
  (fun '((_ as s), (_ as random_var_freq)) retval =>
  (EX (heap1: (@list Z))  (orderpos1: (@list Z))  (seed_value1: fp64)  (seed_shadow1: Z) ,
  “ (order_select_post n retval heap0 heap1 orderpos1 assigns0 trail0 qhead ) ”
  &&  “ (fp64_eq seed_value1 (Z_to_fp64 (seed_shadow1))) ”
  &&  “ (1 <= seed_shadow1) ”
  &&  “ (seed_shadow1 <= 2147483646) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "random_seed")) # Double  |-> seed_value1)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos1 )
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap1 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))))
  F.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (heap0: (@list Z)),
ALL (orderpos0: (@list Z)),
ALL (activity0: (@list fp64)),
ALL (orderpos_ptr: Z),
ALL (activity_ptr: Z),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as v)) =>
  (“ (order_unassigned_pre n v heap0 orderpos0 ) ”
  &&  “ (((@Zlength fp64) (activity0)) = n) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos0 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap0 )))
  (fun '((_ as s), (_ as v)) (_ : unit) =>
  (EX (heap1: (@list Z))  (orderpos1: (@list Z)) ,
  “ (order_unassigned_post n v heap0 orderpos0 heap1 orderpos1 ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos1 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap1 )))
  F.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as v)) =>
  (TT && emp ))
  (fun '((_ as s), (_ as v)) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (heap0: (@list Z)),
ALL (orderpos0: (@list Z)),
ALL (activity0: (@list fp64)),
ALL (orderpos_ptr: Z),
ALL (activity_ptr: Z),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as v)) =>
  (“ (order_update_pre n v heap0 orderpos0 ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos0 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap0 )))
  (fun '((_ as s), (_ as v)) (_ : unit) =>
  (EX (heap1: (@list Z))  (orderpos1: (@list Z)) ,
  “ (order_update_post n v heap0 orderpos0 heap1 orderpos1 ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "orderpos")) # Ptr  |-> orderpos_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "activity")) # Ptr  |-> activity_ptr)
  **  (IntArray.seg orderpos_ptr 0 n orderpos1 )
  **  (DoubleArray.seg activity_ptr 0 n activity0 )
  **  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "order") heap1 )))
  F.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32],  * struct "vecp_t")%ctype :=
  fun F =>
ALL (rdw_wl: Z),
HoareFun ([ * struct "solver_t"; i32],  * struct "vecp_t")%ctype
  (fun '((_ as s), (_ as l)) =>
  (“ (0 <= l) ”
  &&  (solver_wlists_handle s rdw_wl )))
  (fun '((_ as s), (_ as l)) retval =>
  (“ (retval = (Vecp.slot (rdw_wl) (l))) ”
  &&  (solver_wlists_handle s rdw_wl )))
  F.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (lim: (@list Z)),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "trail_lim") lim )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (lim))) ”
  &&  “ ((lim = z_nil) -> (retval = 0)) ”
  &&  (Veci.rep &(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "trail_lim") lim )))
  F.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype :=
  fun F =>
HoareFun ([ * struct "clause_t"], i32)%ctype
  (fun c =>
  (“ (0 <= c) ”
  &&  “ (tagged_word c ) ”
  &&  “ (0 <= (tag_lit (c))) ”
  &&  “ ((tag_lit (c)) <= INT_MAX) ”
  &&  emp))
  (fun c retval =>
  (“ (retval = (tag_lit (c))) ”
  &&  emp))
  F.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype :=
  fun F =>
HoareFun ([ * struct "clause_t"], i32)%ctype
  (fun c =>
  (“ (0 <= c) ”
  &&  emp))
  (fun c retval =>
(orp
  (“ (clause_is_lit_result c retval ) ”
  &&  “ (retval = 1) ”
  &&  “ ((is_tag (c)) = msat_true) ”
  &&  emp)
  (“ (clause_is_lit_result c retval ) ”
  &&  “ (retval = 0) ”
  &&  “ ((is_tag (c)) = msat_false) ”
  &&  emp)))
  F.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "clause_t")%ctype :=
  fun F =>
HoareFun ([i32],  * struct "clause_t")%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (tag_of_lit (l))) ”
  &&  emp))
  F.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype :=
  fun F =>
ALL (header_2: Z),
HoareFun ([ * struct "clause_t"], i32)%ctype
  (fun c =>
  (“ (0 <= header_2) ”
  &&  (((clause_hdr_addr (c))) # Int  |-> header_2)))
  (fun c retval =>
  (“ (retval = (header_2 % ( 2 ) )) ”
  &&  (((clause_hdr_addr (c))) # Int  |-> header_2)))
  F.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"],  * i32)%ctype :=
  fun F =>
HoareFun ([ * struct "clause_t"],  * i32)%ctype
  (fun c =>
  (TT && emp ))
  (fun c retval =>
  (“ (retval = (clause_lits_addr (c))) ”
  &&  emp))
  F.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype :=
  fun F =>
ALL (header_2: Z),
HoareFun ([ * struct "clause_t"], i32)%ctype
  (fun c =>
  (“ (0 <= header_2) ”
  &&  (((clause_hdr_addr (c))) # Int  |-> header_2)))
  (fun c retval =>
  (“ (retval = (header_2 ÷ 2 )) ”
  &&  (((clause_hdr_addr (c))) # Int  |-> header_2)))
  F.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (TT && emp ))
  (fun value retval =>
(orp
  (“ (value <> INT_MIN) ”
  &&  “ (retval = (value - 1 )) ”
  &&  emp)
  (“ (value = INT_MIN) ”
  &&  “ (retval = value) ”
  &&  emp)))
  F.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition setnvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition addclause_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_new_spec : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition bounded_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.bounded_index.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.original.
Definition zero_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.zero_index.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition bounded : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.bounded.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.original.
Definition sentinel : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_new.default.
End WithCEnv.
End veci_new.
End Specs.

Module FnPtrSpec.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_reducedb" ) ) Specs.solver_reducedb.default.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_propagate" ) ) Specs.solver_propagate.default.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_analyze" ) ) Specs.solver_analyze.default.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "enqueue" ) ) Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_simplify" ) ) Specs.clause_simplify.default.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_remove" ) ) Specs.clause_remove.default.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition clause_new_spec : Assertion :=
  func_ptr_spec ( &( "clause_new" ) ) Specs.clause_new.clause_new_spec.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "act_clause_decay" ) ) Specs.act_clause_decay.default.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "act_clause_bump" ) ) Specs.act_clause_bump.default.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "act_var_decay" ) ) Specs.act_var_decay.default.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "act_var_bump" ) ) Specs.act_var_bump.default.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "order_select" ) ) Specs.order_select.default.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "order_unassigned" ) ) Specs.order_unassigned.default.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "order_assigned" ) ) Specs.order_assigned.default.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "order_update" ) ) Specs.order_update.default.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_read_wlist" ) ) Specs.solver_read_wlist.default.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_dlevel" ) ) Specs.solver_dlevel.default.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_read_lit" ) ) Specs.clause_read_lit.default.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_is_lit" ) ) Specs.clause_is_lit.default.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_from_lit" ) ) Specs.clause_from_lit.default.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_learnt" ) ) Specs.clause_learnt.default.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_begin" ) ) Specs.clause_begin.default.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_size" ) ) Specs.clause_size.default.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minisat_simpdb_props_after_propagation" ) ) Specs.minisat_simpdb_props_after_propagation.default.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition setnvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition addclause_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition solver_new_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition bounded_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.bounded_index.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.original.
Definition zero_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.zero_index.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition bounded : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.bounded.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.original.
Definition sentinel : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_new.default.
End WithCEnv.
End veci_new.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_internal_h_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
