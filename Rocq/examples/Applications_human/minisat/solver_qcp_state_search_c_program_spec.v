From Stdlib Require Import Reals.
Local Open Scope R_scope.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export solver_qcp_state_search_c_program.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Module Export ProgramPredicates := solver_qcp_state_search_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver_search.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32; i32], i8)%ctype :=
  fun F_2 =>
ALL (search_wl: Z),
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (A_inst: (@list literal)),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"; i32; i32], i8)%ctype
  (fun '((_ as s), ((_ as nof_conflicts), (_ as nof_learnts))) =>
  ((solver_search_pre s n F A_arr A_inst M search_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as nof_conflicts), (_ as nof_learnts))) retval =>
  (“ ((-1) <= retval) ”
  &&  “ (retval <= 1) ”
  &&  (solver_search_result s n F A_arr A_inst retval search_wl M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  F_2.
End WithCEnv.
End solver_search.
Module solver_progress.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], (CT_basic CT_double))%ctype :=
  fun F =>
ALL (n: Z),
ALL (assigns0: (@list Z)),
ALL (levels0: (@list Z)),
ALL (assigns_ptr: Z),
ALL (levels_ptr: Z),
HoareFun ([ * struct "solver_t"], (CT_basic CT_double))%ctype
  (fun s =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (assigns0)) = n) ”
  &&  “ (((@Zlength Z) (levels0)) = n) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "levels")) # Ptr  |-> levels_ptr)
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (IntArray.seg levels_ptr 0 n levels0 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  (fun s retval =>
  (“ (msat_fp64_value retval ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "size")) # Int  |-> n)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "assigns")) # Ptr  |-> assigns_ptr)
  **  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "levels")) # Ptr  |-> levels_ptr)
  **  (CharArray.seg assigns_ptr 0 n assigns0 )
  **  (IntArray.seg levels_ptr 0 n levels0 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  F.
End WithCEnv.
End solver_progress.
Module solver_record.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "veci_t"], void)%ctype :=
  fun F =>
ALL (levels_ptr: Z),
ALL (rec_wl: Z),
ALL (rec_n: Z),
ALL (rec_F: cnf),
ALL (rec_A_arr: (@list literal)),
ALL (rec_A_inst: (@list literal)),
ALL (M: msolver),
ALL (rec_words: (@list Z)),
HoareFun ([ * struct "solver_t";  * struct "veci_t"], void)%ctype
  (fun '((_ as s), (_ as cls)) =>
  ((solver_record_pre_at s cls levels_ptr rec_n rec_F rec_A_arr rec_A_inst M rec_words rec_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  (fun '((_ as s), (_ as cls)) (_ : unit) =>
  ((solver_record_post_at s cls levels_ptr rec_n rec_F rec_A_arr rec_A_inst M rec_words 1 rec_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  F.
End WithCEnv.
End solver_record.
Module solver_canceluntil.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
ALL (M: msolver),
ALL (wl: Z),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as level)) =>
  ((solver_cancel_pre s level M wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  (fun '((_ as s), (_ as level)) (_ : unit) =>
  ((solver_cancel_post s level M wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  F.
End WithCEnv.
End solver_canceluntil.
Module assume.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F =>
ALL (asg: Z),
ALL (lvl: Z),
ALL (n: Z),
ALL (cap: Z),
ALL (qtail: Z),
ALL (s0: Z),
ALL (l0: Z),
ALL (assigns: (@list Z)),
ALL (levels: (@list Z)),
ALL (reasons: (@list Z)),
ALL (trail: (@list Z)),
ALL (lim: (@list Z)),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as l)) =>
  (“ (s = s0) ”
  &&  “ (l = l0) ”
  &&  “ (((@Znth Z) ((lit_var_c (l0))) (assigns) (0)) = 0) ”
  &&  “ (((@Zlength Z) (lim)) < n) ”
  &&  “ (enqueue_input n l0 qtail assigns levels reasons trail ) ”
  &&  ((&(((RE_const (s) (FET_struct "solver_t"))) ->ₛ "qhead")) # Int  |-> qtail)
  **  (enqueue_state_at s asg lvl n cap qtail assigns levels reasons trail lim )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  (fun '((_ as s), (_ as l)) (_ : unit) =>
  ((assume_post_at s asg lvl l0 n cap qtail assigns levels reasons trail lim )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "true" ) )) # Int  |-> 1)))
  F.
End WithCEnv.
End assume.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_reducedb.default.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_propagate.default.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t";  * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_analyze.default.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32;  * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.enqueue.default.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], i8)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_simplify.default.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_remove.default.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition clause_new_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32; i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_new.clause_new_spec.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_clause_decay.default.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t";  * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_clause_bump.default.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_var_decay.default.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.act_var_bump.default.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; (CT_basic CT_float)], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_select.default.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_unassigned.default.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_assigned.default.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.order_update.default.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"; i32],  * struct "vecp_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_read_wlist.default.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.solver_dlevel.default.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_read_lit.default.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_is_lit.default.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_from_lit.default.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_learnt.default.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_begin.default.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.clause_size.default.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.Specs.minisat_simpdb_props_after_propagation.default.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_setnvars_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
  fun F_2 =>
ALL (nv: Z),
ALL (F: cnf),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (solver_update_ready nv F (@nil literal) M ) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= (Z.max ((ms_cap (M))) ((INT_MAX ÷ 4 )))) ”
  &&  (solver_incremental_ownership_at s M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  (fun '((_ as s), (_ as n)) (_ : unit) =>
  (EX (Mnew: msolver) ,
  “ (nv <= (ms_size (Mnew))) ”
  &&  “ (solver_update_ready (ms_size (Mnew)) F (@nil literal) Mnew ) ”
  &&  “ (solver_query_watch_ready Mnew ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mnew)) = 0) ”
  &&  “ ((ms_size (Mnew)) = (Z.max (nv) (n))) ”
  &&  (solver_incremental_ownership_at s Mnew )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  F_2.
Definition setnvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = (MiniSatTarget.signed_low32 ((stats_conflicts ((ms_stats (M))))))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.
Definition solver_nconflicts_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nclauses_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) ((db_words ((ms_prob (M))))))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.
Definition solver_nclauses_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nvars_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = (ms_size (M))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.
Definition solver_nvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_solve_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype :=
  fun F_2 =>
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (M: msolver),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ (solver_assumptions_entry_ready A_arr M ) ”
  &&  (solver_incremental_ownership_at s M )
  **  (assumptions_array n begin endvar A_arr )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (EX (Mout: msolver) ,
  “ (solver_public_query_entry n F Mout ) ”
  &&  “ (solver_query_reuse_guard Mout ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout ) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_query_ready n F Mout ) ”
  &&  “ (((@Zlength Z) ((ms_model (Mout)))) = n) ”
  &&  “ (model_is_total (ms_model (Mout)) ) ”
  &&  “ (models (rho_of_model ((ms_model (Mout)))) F ) ”
  &&  “ (assumptions_true_under (rho_of_model ((ms_model (Mout)))) A_arr ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (solver_query_watch_ready Mout ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
(orp
  (EX (Mout_2: msolver) ,
  “ (solver_public_query_entry n F Mout_2 ) ”
  &&  “ (solver_query_reuse_guard Mout_2 ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n (cnf_with_units (F) (A_arr)) ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (cnf_unsat n F ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_3: msolver) ,
  “ (solver_public_query_entry n F Mout_3 ) ”
  &&  “ (solver_query_reuse_guard Mout_3 ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout_3 ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n (cnf_with_units (F) (A_arr)) ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_3)) = 0) ”
  &&  “ (solver_query_watch_ready Mout_3 ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout_3 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))))
  F_2.
Definition solver_solve_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_simplify_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F_2 =>
ALL (n: Z),
ALL (F: cnf),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  (solver_incremental_ownership_at s M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun s retval =>
(orp
  (EX (Mout: msolver) ,
  “ (solver_update_ready n F (@nil literal) Mout ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n F ) ”
  &&  “ (solver_public_query_entry n F Mout ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (solver_query_reuse_guard Mout ) ”
  &&  (solver_incremental_ownership_at s Mout )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_2: msolver) ,
  “ (solver_update_ready n F (@nil literal) Mout_2 ) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_query_ready n F Mout_2 ) ”
  &&  “ (solver_query_reuse_guard Mout_2 ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (solver_query_watch_ready Mout_2 ) ”
  &&  (solver_incremental_ownership_at s Mout_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F_2.
Definition solver_simplify_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_addclause_incremental_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype :=
  fun F_2 =>
ALL (n: Z),
ALL (input_bound: Z),
ALL (F: cnf),
ALL (M: msolver),
ALL (input: (@list Z)),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ (0 <= input_bound) ”
  &&  “ (input_bound <= (Z.max ((ms_cap (M))) ((INT_MAX ÷ 4 )))) ”
  &&  “ (endvar = (begin + (((@Zlength Z) (input)) * sizeof(INT)))) ”
  &&  “ (((2 * ((@Zlength Z) (input)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((@Forall Z) (lit_wf_c (input_bound)) input ) ”
  &&  (solver_incremental_ownership_at s M )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) input )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (EX (Mout: msolver)  (current: (@list Z))  (Fnew: cnf) ,
  “ (((@Zlength Z) (current)) = ((@Zlength Z) (input))) ”
  &&  “ (n <= (ms_size (Mout))) ”
  &&  “ (solver_query_watch_ready Mout ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_update_ready (ms_size (Mout)) Fnew (@nil literal) Mout ) ”
  &&  “ forall (rho : valuation), (((models rho Fnew ) -> (models rho (cnf_add_clause (F) (input)) )) /\ ((models rho (cnf_add_clause (F) (input)) ) -> (models rho Fnew ))) ”
  &&  (solver_incremental_ownership_at s Mout )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) current )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_2: msolver)  (current_2: (@list Z)) ,
  “ (((@Zlength Z) (current_2)) = ((@Zlength Z) (input))) ”
  &&  “ (n <= (ms_size (Mout_2))) ”
  &&  “ (solver_query_watch_ready Mout_2 ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat (Z.max (n) (input_bound)) (cnf_add_clause (F) (input)) ) ”
  &&  “ (solver_update_ready (ms_size (Mout_2)) F (@nil literal) Mout_2 ) ”
  &&  (solver_incremental_ownership_at s Mout_2 )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) current_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F_2.
Definition addclause_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_new_spec : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition bounded_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.bounded_index.
Definition zero_index : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.zero_index.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_var.original.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition bounded : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.bounded.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.original.
Definition sentinel : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.Specs.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_new.default.
End WithCEnv.
End veci_new.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double)], i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_budget_to_int.default.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.irand.default.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double)], (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.drand.default.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32; i32; i32;  * i32],  * struct "vecp_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_vecp_array_grow.default.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * (CT_basic CT_double); i32; i32; i32;  * i32],  * (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_double_array_grow.default.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32;  * i32],  * i8)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_char_array_grow.default.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32; i32; i32;  * i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_ptr_array_grow.default.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_int_array_grow.default.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "clause_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_clause_free.default.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32],  * struct "clause_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_clause_alloc.default.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.minisat_solver_alloc.default.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([(CT_basic CT_double); (CT_basic CT_double)], (CT_basic CT_double))%ctype := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.Specs.pow.default.
End WithCEnv.
End pow.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * void; i32;  * i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.Specs.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End Specs.

Module FnPtrSpec.
Module solver_search.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_search" ) ) Specs.solver_search.default.
End WithCEnv.
End solver_search.
Module solver_progress.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_progress" ) ) Specs.solver_progress.default.
End WithCEnv.
End solver_progress.
Module solver_record.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_record" ) ) Specs.solver_record.default.
End WithCEnv.
End solver_record.
Module solver_canceluntil.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver_canceluntil" ) ) Specs.solver_canceluntil.default.
End WithCEnv.
End solver_canceluntil.
Module assume.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "assume" ) ) Specs.assume.default.
End WithCEnv.
End assume.
Module solver_reducedb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_reducedb.default.
End WithCEnv.
End solver_reducedb.
Module solver_propagate.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_propagate.default.
End WithCEnv.
End solver_propagate.
Module solver_analyze.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_analyze.default.
End WithCEnv.
End solver_analyze.
Module enqueue.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.enqueue.default.
End WithCEnv.
End enqueue.
Module clause_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_simplify.default.
End WithCEnv.
End clause_simplify.
Module clause_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_remove.default.
End WithCEnv.
End clause_remove.
Module clause_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition clause_new_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_new.clause_new_spec.
End WithCEnv.
End clause_new.
Module act_clause_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_clause_decay.default.
End WithCEnv.
End act_clause_decay.
Module act_clause_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_clause_bump.default.
End WithCEnv.
End act_clause_bump.
Module act_var_decay.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_var_decay.default.
End WithCEnv.
End act_var_decay.
Module act_var_bump.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.act_var_bump.default.
End WithCEnv.
End act_var_bump.
Module order_select.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_select.default.
End WithCEnv.
End order_select.
Module order_unassigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_unassigned.default.
End WithCEnv.
End order_unassigned.
Module order_assigned.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_assigned.default.
End WithCEnv.
End order_assigned.
Module order_update.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.order_update.default.
End WithCEnv.
End order_update.
Module solver_read_wlist.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_read_wlist.default.
End WithCEnv.
End solver_read_wlist.
Module solver_dlevel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.solver_dlevel.default.
End WithCEnv.
End solver_dlevel.
Module clause_read_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_read_lit.default.
End WithCEnv.
End clause_read_lit.
Module clause_is_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_is_lit.default.
End WithCEnv.
End clause_is_lit.
Module clause_from_lit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_from_lit.default.
End WithCEnv.
End clause_from_lit.
Module clause_learnt.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_learnt.default.
End WithCEnv.
End clause_learnt.
Module clause_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_begin.default.
End WithCEnv.
End clause_begin.
Module clause_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.clause_size.default.
End WithCEnv.
End clause_size.
Module minisat_simpdb_props_after_propagation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_internal_h_program_spec.FnPtrSpec.minisat_simpdb_props_after_propagation.default.
End WithCEnv.
End minisat_simpdb_props_after_propagation.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_setnvars_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_setnvars" ) ) Specs.solver_setnvars.solver_setnvars_incremental_spec.
Definition setnvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_nconflicts" ) ) Specs.solver_nconflicts.solver_nconflicts_incremental_spec.
Definition solver_nconflicts_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nclauses_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_nclauses" ) ) Specs.solver_nclauses.solver_nclauses_incremental_spec.
Definition solver_nclauses_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_nvars_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_nvars" ) ) Specs.solver_nvars.solver_nvars_incremental_spec.
Definition solver_nvars_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_solve_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_solve" ) ) Specs.solver_solve.solver_solve_incremental_spec.
Definition solver_solve_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_simplify_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_simplify" ) ) Specs.solver_simplify.solver_simplify_incremental_spec.
Definition solver_simplify_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_addclause_incremental_spec : Assertion :=
  func_ptr_spec ( &( "solver_addclause" ) ) Specs.solver_addclause.solver_addclause_incremental_spec.
Definition addclause_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_new_spec : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition bounded_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.bounded_index.
Definition zero_index : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.zero_index.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_var.original.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition bounded : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.bounded.
Definition original : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.original.
Definition sentinel : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.solver_qcp_h_program_spec.FnPtrSpec.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_new.default.
End WithCEnv.
End veci_new.
Module minisat_budget_to_int.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_budget_to_int.default.
End WithCEnv.
End minisat_budget_to_int.
Module irand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.irand.default.
End WithCEnv.
End irand.
Module drand.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.drand.default.
End WithCEnv.
End drand.
Module minisat_vecp_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_vecp_array_grow.default.
End WithCEnv.
End minisat_vecp_array_grow.
Module minisat_double_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_double_array_grow.default.
End WithCEnv.
End minisat_double_array_grow.
Module minisat_char_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_char_array_grow.default.
End WithCEnv.
End minisat_char_array_grow.
Module minisat_ptr_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_ptr_array_grow.default.
End WithCEnv.
End minisat_ptr_array_grow.
Module minisat_int_array_grow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_int_array_grow.default.
End WithCEnv.
End minisat_int_array_grow.
Module minisat_clause_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_clause_free.default.
End WithCEnv.
End minisat_clause_free.
Module minisat_clause_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_clause_alloc.default.
End WithCEnv.
End minisat_clause_alloc.
Module minisat_solver_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.minisat_solver_alloc.default.
End WithCEnv.
End minisat_solver_alloc.
Module pow.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.minisat_qcp_compat_h_program_spec.FnPtrSpec.pow.default.
End WithCEnv.
End pow.
Module qcp_qcp_assert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.qcp_qcp_assert.default.
End WithCEnv.
End qcp_qcp_assert.
Module vec_ptr_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_free.default.
End WithCEnv.
End vec_ptr_array_free.
Module vec_ptr_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_realloc.default.
End WithCEnv.
End vec_ptr_array_realloc.
Module vec_ptr_array_alloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_ptr_array_alloc.default.
End WithCEnv.
End vec_ptr_array_alloc.
Module vec_int_array_free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_free.default.
End WithCEnv.
End vec_int_array_free.
Module vec_int_array_realloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_int_array_realloc.default.
End WithCEnv.
End vec_int_array_realloc.
Module vec_resource_stop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_runtime_h_program_spec.FnPtrSpec.vec_resource_stop.default.
End WithCEnv.
End vec_resource_stop.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutclause_t : @RecordLayoutclause_t CEnv solver_qcp_state_search_c_program.ProgramArch.pointer_model}.
Definition solver_setnvars_sig : FuncSig := ([ * struct "solver_t"; i32], void)%ctype.

Definition solver_setnvars_solver_setnvars_incremental_spec : naive_C_Rules.Spec solver_setnvars_sig :=
  fun F_2 =>
ALL (nv: Z),
ALL (F: cnf),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (solver_update_ready nv F (@nil literal) M ) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= (Z.max ((ms_cap (M))) ((INT_MAX ÷ 4 )))) ”
  &&  (solver_incremental_ownership_at s M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  (fun '((_ as s), (_ as n)) (_ : unit) =>
  (EX (Mnew: msolver) ,
  “ (nv <= (ms_size (Mnew))) ”
  &&  “ (solver_update_ready (ms_size (Mnew)) F (@nil literal) Mnew ) ”
  &&  “ (solver_query_watch_ready Mnew ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mnew)) = 0) ”
  &&  “ ((ms_size (Mnew)) = (Z.max (nv) (n))) ”
  &&  (solver_incremental_ownership_at s Mnew )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  F_2.

Definition solver_setnvars_setnvars_spec : naive_C_Rules.Spec solver_setnvars_sig :=
  fun F =>
ALL (sn_F: cnf),
ALL (sn_A_arr: (@list literal)),
ALL (sn_A_inst: (@list literal)),
ALL (sn_M: msolver),
ALL (sn_root: Z),
HoareFun ([ * struct "solver_t"; i32], void)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= (Z.max ((ms_cap (sn_M))) ((INT_MAX ÷ 4 )))) ”
  &&  “ ((2 * (ms_cap (sn_M)) ) <= INT_MAX) ”
  &&  “ (solver_support_inv (ms_size (sn_M)) sn_F sn_A_arr sn_A_inst sn_root sn_M ) ”
  &&  (solver_rep_growable s sn_M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  (fun '((_ as s), (_ as n)) (_ : unit) =>
  (EX (Mnew: msolver) ,
  “ ((ms_size (sn_M)) <= (ms_size (Mnew))) ”
  &&  “ ((ms_cap (sn_M)) <= (ms_cap (Mnew))) ”
  &&  “ ((2 * (ms_cap (Mnew)) ) <= INT_MAX) ”
  &&  “ ((ms_root_level (Mnew)) = (ms_root_level (sn_M))) ”
  &&  “ (solver_support_inv (ms_size (Mnew)) sn_F sn_A_arr sn_A_inst sn_root Mnew ) ”
  &&  “ (((((@Zlength Z) ((mt_lim ((ms_core (sn_M)))))) = 0) /\ (((ms_capacity_root_propagation_pending (sn_M)) = 0) /\ (msolver_seed_shadow sn_M ))) -> ((((@Zlength Z) ((mt_lim ((ms_core (Mnew)))))) = 0) /\ (((ms_capacity_root_propagation_pending (Mnew)) = 0) /\ (msolver_seed_shadow Mnew )))) ”
  &&  “ ((minisat_watch_completed sn_M ) -> (minisat_watch_completed Mnew )) ”
  &&  “ ((ms_size (Mnew)) = (Z.max ((ms_size (sn_M))) (n))) ”
  &&  (solver_rep_growable s Mnew )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)))
  F.

Definition solver_nconflicts_sig : FuncSig := ([ * struct "solver_t"], i32)%ctype.

Definition solver_nconflicts_solver_nconflicts_incremental_spec : naive_C_Rules.Spec solver_nconflicts_sig :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = (MiniSatTarget.signed_low32 ((stats_conflicts ((ms_stats (M))))))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.

Definition solver_nconflicts_solver_nconflicts_spec : naive_C_Rules.Spec solver_nconflicts_sig :=
  fun F =>
ALL (conflicts: Z),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_conflict_count_cell s conflicts )))
  (fun s retval =>
  (“ (retval = (MiniSatTarget.signed_low32 (conflicts))) ”
  &&  (solver_conflict_count_cell s conflicts )))
  F.

Definition solver_nclauses_sig : FuncSig := ([ * struct "solver_t"], i32)%ctype.

Definition solver_nclauses_solver_nclauses_incremental_spec : naive_C_Rules.Spec solver_nclauses_sig :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) ((db_words ((ms_prob (M))))))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.

Definition solver_nclauses_solver_nclauses_spec : naive_C_Rules.Spec solver_nclauses_sig :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_clauses_rep s l )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (solver_clauses_rep s l )))
  F.

Definition solver_nvars_sig : FuncSig := ([ * struct "solver_t"], i32)%ctype.

Definition solver_nvars_solver_nvars_incremental_spec : naive_C_Rules.Spec solver_nvars_sig :=
  fun F =>
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_incremental_ownership_at s M )))
  (fun s retval =>
  (“ (retval = (ms_size (M))) ”
  &&  (solver_incremental_ownership_at s M )))
  F.

Definition solver_nvars_solver_nvars_spec : naive_C_Rules.Spec solver_nvars_sig :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_size_cell s n )))
  (fun s retval =>
  (“ (retval = n) ”
  &&  (solver_size_cell s n )))
  F.

Definition solver_solve_sig : FuncSig := ([ * struct "solver_t";  * i32;  * i32], i32)%ctype.

Definition solver_solve_solver_solve_incremental_spec : naive_C_Rules.Spec solver_solve_sig :=
  fun F_2 =>
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (M: msolver),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ (solver_assumptions_entry_ready A_arr M ) ”
  &&  (solver_incremental_ownership_at s M )
  **  (assumptions_array n begin endvar A_arr )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (EX (Mout: msolver) ,
  “ (solver_public_query_entry n F Mout ) ”
  &&  “ (solver_query_reuse_guard Mout ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout ) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_query_ready n F Mout ) ”
  &&  “ (((@Zlength Z) ((ms_model (Mout)))) = n) ”
  &&  “ (model_is_total (ms_model (Mout)) ) ”
  &&  “ (models (rho_of_model ((ms_model (Mout)))) F ) ”
  &&  “ (assumptions_true_under (rho_of_model ((ms_model (Mout)))) A_arr ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (solver_query_watch_ready Mout ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
(orp
  (EX (Mout_2: msolver) ,
  “ (solver_public_query_entry n F Mout_2 ) ”
  &&  “ (solver_query_reuse_guard Mout_2 ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n (cnf_with_units (F) (A_arr)) ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (cnf_unsat n F ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_3: msolver) ,
  “ (solver_public_query_entry n F Mout_3 ) ”
  &&  “ (solver_query_reuse_guard Mout_3 ) ”
  &&  “ (solver_update_ready n F (@nil literal) Mout_3 ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n (cnf_with_units (F) (A_arr)) ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_3)) = 0) ”
  &&  “ (solver_query_watch_ready Mout_3 ) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_incremental_ownership_at s Mout_3 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))))
  F_2.

Definition solver_solve_solver_solve_spec : naive_C_Rules.Spec solver_solve_sig :=
  fun F_2 =>
ALL (solve_wl: Z),
ALL (n: Z),
ALL (F: cnf),
ALL (A_arr: (@list literal)),
ALL (M: msolver),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ (solver_assumptions_entry_ready A_arr M ) ”
  &&  “ (msolver_seed_shadow M ) ”
  &&  (solver_rep_wl s M solve_wl )
  **  (assumptions_array n begin endvar A_arr )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (EX (Msat: msolver) ,
  “ (retval = 1) ”
  &&  “ ((ms_size (Msat)) = n) ”
  &&  “ (((@Zlength Z) ((ms_model (Msat)))) = n) ”
  &&  “ (model_is_total (ms_model (Msat)) ) ”
  &&  “ (models (rho_of_model ((ms_model (Msat)))) F ) ”
  &&  “ (assumptions_true_under (rho_of_model ((ms_model (Msat)))) A_arr ) ”
  &&  “ (solver_query_ready n F Msat ) ”
  &&  “ (msolver_seed_shadow Msat ) ”
  &&  “ ((ms_cap (Msat)) = (ms_cap (M))) ”
  &&  “ ((solver_query_reuse_guard M ) -> (minisat_watch_completed Msat )) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_rep_wl s Msat solve_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Munsat: msolver) ,
  “ (retval = 0) ”
  &&  “ ((ms_size (Munsat)) = n) ”
  &&  “ (cnf_unsat n (cnf_with_units (F) (A_arr)) ) ”
  &&  “ ((ms_cap (Munsat)) = (ms_cap (M))) ”
  &&  “ ((solver_query_reuse_guard M ) -> (((solver_base_recovery n F Munsat ) /\ (solver_query_reentry n F Munsat )) /\ (msolver_seed_shadow Munsat ))) ”
  &&  (assumptions_array n begin endvar A_arr )
  **  (solver_rep_wl s Munsat solve_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "var_Undef" ) )) # Int  |-> (-1))
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F_2.

Definition solver_simplify_sig : FuncSig := ([ * struct "solver_t"], i32)%ctype.

Definition solver_simplify_solver_simplify_incremental_spec : naive_C_Rules.Spec solver_simplify_sig :=
  fun F_2 =>
ALL (n: Z),
ALL (F: cnf),
ALL (M: msolver),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  (solver_incremental_ownership_at s M )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun s retval =>
(orp
  (EX (Mout: msolver) ,
  “ (solver_update_ready n F (@nil literal) Mout ) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat n F ) ”
  &&  “ (solver_public_query_entry n F Mout ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (solver_query_reuse_guard Mout ) ”
  &&  (solver_incremental_ownership_at s Mout )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_2: msolver) ,
  “ (solver_update_ready n F (@nil literal) Mout_2 ) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_query_ready n F Mout_2 ) ”
  &&  “ (solver_query_reuse_guard Mout_2 ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (solver_query_watch_ready Mout_2 ) ”
  &&  (solver_incremental_ownership_at s Mout_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F_2.

Definition solver_simplify_solver_simplify_spec : naive_C_Rules.Spec solver_simplify_sig :=
  fun F =>
ALL (smp_n: Z),
ALL (smp_F: cnf),
ALL (smp_A_arr: (@list literal)),
ALL (M: msolver),
ALL (levels_ptr: Z),
ALL (smp_wl: Z),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_simplify_pre_at s smp_n smp_F smp_A_arr M levels_ptr smp_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun s retval =>
(orp
  (“ (retval = 0) ”
  &&  (solver_simplify_post_at s smp_n smp_F smp_A_arr M levels_ptr retval smp_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (“ (retval = 1) ”
  &&  (solver_simplify_post_at s smp_n smp_F smp_A_arr M levels_ptr retval smp_wl )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "l_True" ) )) # Char  |-> 1)
  **  ((( &( "l_False" ) )) # Char  |-> (-1))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F.

Definition solver_addclause_sig : FuncSig := ([ * struct "solver_t";  * i32;  * i32], i32)%ctype.

Definition solver_addclause_solver_addclause_incremental_spec : naive_C_Rules.Spec solver_addclause_sig :=
  fun F_2 =>
ALL (n: Z),
ALL (input_bound: Z),
ALL (F: cnf),
ALL (M: msolver),
ALL (input: (@list Z)),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (solver_update_ready n F (@nil literal) M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ (0 <= input_bound) ”
  &&  “ (input_bound <= (Z.max ((ms_cap (M))) ((INT_MAX ÷ 4 )))) ”
  &&  “ (endvar = (begin + (((@Zlength Z) (input)) * sizeof(INT)))) ”
  &&  “ (((2 * ((@Zlength Z) (input)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((@Forall Z) (lit_wf_c (input_bound)) input ) ”
  &&  (solver_incremental_ownership_at s M )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) input )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (EX (Mout: msolver)  (current: (@list Z))  (Fnew: cnf) ,
  “ (((@Zlength Z) (current)) = ((@Zlength Z) (input))) ”
  &&  “ (n <= (ms_size (Mout))) ”
  &&  “ (solver_query_watch_ready Mout ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout)) = 0) ”
  &&  “ (retval = 1) ”
  &&  “ (solver_update_ready (ms_size (Mout)) Fnew (@nil literal) Mout ) ”
  &&  “ forall (rho : valuation), (((models rho Fnew ) -> (models rho (cnf_add_clause (F) (input)) )) /\ ((models rho (cnf_add_clause (F) (input)) ) -> (models rho Fnew ))) ”
  &&  (solver_incremental_ownership_at s Mout )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) current )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (EX (Mout_2: msolver)  (current_2: (@list Z)) ,
  “ (((@Zlength Z) (current_2)) = ((@Zlength Z) (input))) ”
  &&  “ (n <= (ms_size (Mout_2))) ”
  &&  “ (solver_query_watch_ready Mout_2 ) ”
  &&  “ ((ms_capacity_root_propagation_pending (Mout_2)) = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (cnf_unsat (Z.max (n) (input_bound)) (cnf_add_clause (F) (input)) ) ”
  &&  “ (solver_update_ready (ms_size (Mout_2)) F (@nil literal) Mout_2 ) ”
  &&  (solver_incremental_ownership_at s Mout_2 )
  **  (IntArray.seg begin 0 ((@Zlength Z) (input)) current_2 )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F_2.

Definition solver_addclause_addclause_spec : naive_C_Rules.Spec solver_addclause_sig :=
  fun F =>
ALL (ac_F: cnf),
ALL (ac_A_arr: (@list literal)),
ALL (ac_A_inst: (@list literal)),
ALL (ac_M: msolver),
ALL (ac_n: Z),
ALL (ac_input: (@list Z)),
HoareFun ([ * struct "solver_t";  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as begin), (_ as endvar))) =>
  (“ (0 <= ac_n) ”
  &&  “ (ac_n <= (Z.max ((ms_cap (ac_M))) ((INT_MAX ÷ 4 )))) ”
  &&  “ ((2 * (ms_cap (ac_M)) ) <= INT_MAX) ”
  &&  “ (endvar = (begin + (((@Zlength Z) (ac_input)) * sizeof(INT)))) ”
  &&  “ (((2 * ((@Zlength Z) (ac_input)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((@Forall Z) (lit_wf_c (ac_n)) ac_input ) ”
  &&  “ (solver_shape ac_M ) ”
  &&  “ (solver_support_inv (ms_size (ac_M)) ac_F ac_A_arr ac_A_inst 0 ac_M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (ac_M)) = 0) ”
  &&  “ (((@Zlength Z) ((mt_lim ((ms_core (ac_M)))))) = 0) ”
  &&  “ (msolver_seed_shadow ac_M ) ”
  &&  (solver_rep_growable s ac_M )
  **  (IntArray.seg begin 0 ((@Zlength Z) (ac_input)) ac_input )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0)))
  (fun '((_ as s), ((_ as begin), (_ as endvar))) retval =>
(orp
  (“ (retval = 1) ”
  &&  (addclause_support_post_at s begin ac_n ac_F ac_A_arr ac_A_inst ac_M ac_input retval )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))
  (“ (retval = 0) ”
  &&  (addclause_support_post_at s begin ac_n ac_F ac_A_arr ac_A_inst ac_M ac_input retval )
  **  ((( &( "l_Undef" ) )) # Char  |-> 0)
  **  ((( &( "lit_Undef" ) )) # Int  |-> (-2))
  **  ((( &( "true" ) )) # Int  |-> 1)
  **  ((( &( "false" ) )) # Int  |-> 0))))
  F.

End NamedFunctionSpecs.
