From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.minisat Require Export solver_qcp_h_program.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minisat.vec_qcp_lib.
Require Import SimpleC.EE.Applications_human.minisat.solver_qcp_lib.
Module Export ProgramPredicates := solver_qcp_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition setnvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"; i32], void)%ctype :=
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
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (conflicts: Z),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_conflict_count_cell s conflicts )))
  (fun s retval =>
  (“ (retval = (MiniSatTarget.signed_low32 (conflicts))) ”
  &&  (solver_conflict_count_cell s conflicts )))
  F.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_clauses_rep s l )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (solver_clauses_rep s l )))
  F.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "solver_t"], i32)%ctype
  (fun s =>
  ((solver_size_cell s n )))
  (fun s retval =>
  (“ (retval = n) ”
  &&  (solver_size_cell s n )))
  F.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype :=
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
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : naive_C_Rules.Spec ([ * struct "solver_t"], i32)%ctype :=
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
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition addclause_spec : naive_C_Rules.Spec ([ * struct "solver_t";  * i32;  * i32], i32)%ctype :=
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
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_new_spec : naive_C_Rules.Spec ([],  * struct "solver_t")%ctype :=
  fun F =>
HoareFun ([],  * struct "solver_t")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (EX (M: msolver) ,
  “ (retval <> 0) ”
  &&  “ ((ms_size (M)) = 0) ”
  &&  “ ((ms_cap (M)) = 0) ”
  &&  “ (solver_update_ready 0 cnf_nil (@nil literal) M ) ”
  &&  “ (solver_query_watch_ready M ) ”
  &&  “ ((ms_capacity_root_propagation_pending (M)) = 0) ”
  &&  “ (solver_normal_root 0 cnf_nil M ) ”
  &&  (solver_incremental_ownership_at retval M )))
  F.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_sign_c (l))) ”
  &&  emp))
  F.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition bounded_index : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
ALL (lv_bound_n: Z),
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l < (2 * lv_bound_n )) ”
  &&  “ (0 <= lv_bound_n) ”
  &&  “ ((2 * lv_bound_n ) <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_var_c (l))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < lv_bound_n) ”
  &&  emp))
  F.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_var_c (l))) ”
  &&  emp))
  F.
Definition zero_index : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
ALL (lv_asg: Z),
ALL (lv_assigns: (@list Z)),
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l < (2 * ((@Zlength Z) (lv_assigns)) )) ”
  &&  “ ((2 * ((@Zlength Z) (lv_assigns)) ) <= INT_MAX) ”
  &&  “ (((@Znth Z) ((lit_var_c (l))) (lv_assigns) (0)) = 0) ”
  &&  (((lv_asg + ((lit_var_c (l)) * sizeof(CHAR)))) # Char  |-> ((@Znth Z) ((lit_var_c (l))) (lv_assigns) (0)))
  **  (CharArray.missing_i lv_asg (lit_var_c (l)) 0 ((@Zlength Z) (lv_assigns)) lv_assigns )))
  (fun l retval =>
  (“ (retval = (lit_var_c (l))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < ((@Zlength Z) (lv_assigns))) ”
  &&  “ ((Znth (retval - 0 ) lv_assigns 0) = 0) ”
  &&  (((lv_asg + (retval * sizeof(CHAR)))) # Char  |-> (Znth (retval - 0 ) lv_assigns 0))
  **  (CharArray.missing_i lv_asg retval 0 ((@Zlength Z) (lv_assigns)) lv_assigns )))
  F.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition bounded : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
ALL (lit_bound_n: Z),
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l < (2 * lit_bound_n )) ”
  &&  “ (0 <= lit_bound_n) ”
  &&  “ ((2 * lit_bound_n ) <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_neg_c (l))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (2 * lit_bound_n )) ”
  &&  emp))
  F.
Definition original : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ (0 <= l) ”
  &&  “ (l <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_neg_c (l))) ”
  &&  emp))
  F.
Definition sentinel : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun l =>
  (“ ((0 - 2 ) <= l) ”
  &&  “ (l <= INT_MAX) ”
  &&  emp))
  (fun l retval =>
  (“ (retval = (lit_neg_c (l))) ”
  &&  emp))
  F.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (0 <= v) ”
  &&  “ ((v + v ) <= INT_MAX) ”
  &&  emp))
  (fun v retval =>
  (“ (retval = (v + v )) ”
  &&  emp))
  F.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t";  * void], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"],  *  * void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "vecp_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"; i32], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"],  * i32)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "veci_t"], void)%ctype := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.Specs.veci_new.default.
End WithCEnv.
End veci_new.
End Specs.

Module FnPtrSpec.
Module solver_setnvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition setnvars_spec : Assertion :=
  func_ptr_spec ( &( "solver_setnvars" ) ) Specs.solver_setnvars.setnvars_spec.
End WithCEnv.
End solver_setnvars.
Module solver_nconflicts.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nconflicts_spec : Assertion :=
  func_ptr_spec ( &( "solver_nconflicts" ) ) Specs.solver_nconflicts.solver_nconflicts_spec.
End WithCEnv.
End solver_nconflicts.
Module solver_nclauses.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nclauses_spec : Assertion :=
  func_ptr_spec ( &( "solver_nclauses" ) ) Specs.solver_nclauses.solver_nclauses_spec.
End WithCEnv.
End solver_nclauses.
Module solver_nvars.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_nvars_spec : Assertion :=
  func_ptr_spec ( &( "solver_nvars" ) ) Specs.solver_nvars.solver_nvars_spec.
End WithCEnv.
End solver_nvars.
Module solver_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_solve_spec : Assertion :=
  func_ptr_spec ( &( "solver_solve" ) ) Specs.solver_solve.solver_solve_spec.
End WithCEnv.
End solver_solve.
Module solver_simplify.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_simplify_spec : Assertion :=
  func_ptr_spec ( &( "solver_simplify" ) ) Specs.solver_simplify.solver_simplify_spec.
End WithCEnv.
End solver_simplify.
Module solver_addclause.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition addclause_spec : Assertion :=
  func_ptr_spec ( &( "solver_addclause" ) ) Specs.solver_addclause.addclause_spec.
End WithCEnv.
End solver_addclause.
Module solver_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition solver_new_spec : Assertion :=
  func_ptr_spec ( &( "solver_new" ) ) Specs.solver_new.solver_new_spec.
End WithCEnv.
End solver_new.
Module lit_sign.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lit_sign" ) ) Specs.lit_sign.default.
End WithCEnv.
End lit_sign.
Module lit_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition bounded_index : Assertion :=
  func_ptr_spec ( &( "lit_var" ) ) Specs.lit_var.bounded_index.
Definition original : Assertion :=
  func_ptr_spec ( &( "lit_var" ) ) Specs.lit_var.original.
Definition zero_index : Assertion :=
  func_ptr_spec ( &( "lit_var" ) ) Specs.lit_var.zero_index.
End WithCEnv.
End lit_var.
Module lit_neg.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition bounded : Assertion :=
  func_ptr_spec ( &( "lit_neg" ) ) Specs.lit_neg.bounded.
Definition original : Assertion :=
  func_ptr_spec ( &( "lit_neg" ) ) Specs.lit_neg.original.
Definition sentinel : Assertion :=
  func_ptr_spec ( &( "lit_neg" ) ) Specs.lit_neg.sentinel.
End WithCEnv.
End lit_neg.
Module toLit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "toLit" ) ) Specs.toLit.default.
End WithCEnv.
End toLit.
Module vecp_remove.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_remove.default.
End WithCEnv.
End vecp_remove.
Module vecp_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_push.default.
End WithCEnv.
End vecp_push.
Module vecp_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_resize.default.
End WithCEnv.
End vecp_resize.
Module vecp_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_size.default.
End WithCEnv.
End vecp_size.
Module vecp_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_begin.default.
End WithCEnv.
End vecp_begin.
Module vecp_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_delete.default.
End WithCEnv.
End vecp_delete.
Module vecp_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vecp_new.default.
End WithCEnv.
End vecp_new.
Module veci_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_push.default.
End WithCEnv.
End veci_push.
Module vec_next_capacity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.vec_next_capacity.default.
End WithCEnv.
End vec_next_capacity.
Module veci_resize.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_resize.default.
End WithCEnv.
End veci_resize.
Module veci_size.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_size.default.
End WithCEnv.
End veci_size.
Module veci_begin.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_begin.default.
End WithCEnv.
End veci_begin.
Module veci_delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_delete.default.
End WithCEnv.
End veci_delete.
Module veci_new.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.minisat.vec_qcp_h_program_spec.FnPtrSpec.veci_new.default.
End WithCEnv.
End veci_new.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsolver_t : @RecordLayoutsolver_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutstats_t : @RecordLayoutstats_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvecp_t : @RecordLayoutvecp_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutveci_t : @RecordLayoutveci_t CEnv solver_qcp_h_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
